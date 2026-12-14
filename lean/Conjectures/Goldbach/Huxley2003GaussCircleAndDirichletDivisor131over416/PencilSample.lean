import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.PencilMoment

/-!
Continuous sampled large sieve for the reciprocal pencil, with C- and d-dependent perturbations and exact clipping. Each horizontal parameter and each aperture may vary by sample. The L1 output is charged by the collision-weighted fourth moment and absolute constants, not by a point count per frequency.
-/

/- RayPin2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


variable {ι : Type*}

def traceL (J : Finset ι) (S : Finset Ray) (F : ι → Ray → ℂ) :=
  ∑ j ∈ J, ‖∑ x ∈ S,F j x‖

def ColumnCap (J : Finset ι) (S : Finset Ray) (ξ : ι → ℕ) (F : ι → Ray → ℂ) (B : ℝ) :=
  ∀ b : ℕ → Ray → ℂ, (∀ i,∀ x ∈ S, ‖b i x‖ ≤ 1) →
    traceL J S (fun j x => F j x * b (ξ j) x) ≤ B

def Pin (J : Finset ι) (S : Finset Ray) (ξ : ι → ℕ) (f : ι → Ray → ℂ) (A : ℝ) :=
  0 ≤ A ∧ ∀ (F : ι → Ray → ℂ) (B : ℝ), 0 ≤ B → ColumnCap J S ξ F B →
    ColumnCap J S ξ (F*f) (B*A)

namespace Pin
variable {J : Finset ι} {S : Finset Ray} {ξ : ι → ℕ} {f g : ι → Ray → ℂ} {A D : ℝ}

theorem congr (h : Pin J S ξ f A) (he : ∀ j ∈ J,∀ x ∈ S, f j x=g j x) :
    Pin J S ξ g A := by
  refine ⟨h.1,fun F B hB hc b hb => ?_⟩
  refine le_trans (le_of_eq ?_) (h.2 F B hB hc b hb)
  apply sum_congr rfl
  intro j hj
  congr 1
  exact sum_congr rfl fun x hx => by simp only [Pi.mul_apply,he j hj x hx]

theorem mono (h : Pin J S ξ f A) (hle : A ≤ D) : Pin J S ξ f D :=
  ⟨h.1.trans hle,fun F B hB hc b hb => (h.2 F B hB hc b hb).trans
    (mul_le_mul_of_nonneg_left hle hB)⟩

theorem one : Pin J S ξ 1 1 := by
  refine ⟨zero_le_one,fun F B _ hc => ?_⟩
  rw [mul_one,mul_one];exact hc

theorem scalar (a : ι → ℂ) (hA : 0 ≤ A) (ha : ∀ j ∈ J, ‖a j‖ ≤ A) :
    Pin J S ξ (fun j _ => a j) A := by
  refine ⟨hA,fun F B _ hc b hb => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc b hb) hA)
  unfold traceL
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  simp only [Pi.mul_apply]
  rw [show (∑ x ∈ S,F j x*a j*b (ξ j) x) = (∑ x ∈ S,F j x*b (ξ j) x)*a j by
    rw [sum_mul];exact sum_congr rfl fun _ _ => by ring,norm_mul]
  exact mul_le_mul_of_nonneg_left (ha j hj) (norm_nonneg _)

theorem constant (a : ℂ) : Pin J S ξ (fun _ _ => a) ‖a‖ :=
  scalar (fun _ => a) (norm_nonneg _) (fun _ _ => le_rfl)

theorem column (w : ℕ → Ray → ℂ) (hw : ∀ i,∀ x ∈ S, ‖w i x‖ ≤ 1) :
    Pin J S ξ (fun j => w (ξ j)) 1 := by
  refine ⟨zero_le_one,fun F B _ hc b hb => ?_⟩
  rw [mul_one]
  simp only [Pi.mul_apply,mul_assoc]
  exact hc (w*b) (fun i x hx => by
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
    exact (mul_le_mul (hw i x hx) (hb i x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem mul (h : Pin J S ξ f A) (h' : Pin J S ξ g D) : Pin J S ξ (f*g) (A*D) := by
  refine ⟨mul_nonneg h.1 h'.1,fun F B hB hc => ?_⟩
  rw [←mul_assoc,←mul_assoc]
  exact h'.2 _ _ (mul_nonneg hB h.1) (h.2 F B hB hc)

theorem pow (h : Pin J S ξ f A) (n : ℕ) : Pin J S ξ (f^n) (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem add (h : Pin J S ξ f A) (h' : Pin J S ξ g D) : Pin J S ξ (f+g) (A+D) := by
  refine ⟨add_nonneg h.1 h'.1,fun F B hB hc b hb => ?_⟩
  rw [mul_add B]
  refine le_trans ?_ (add_le_add (h.2 F B hB hc b hb) (h'.2 F B hB hc b hb))
  unfold traceL
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.mul_apply,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  exact norm_add_le _ _

theorem sum {κ : Type*} (V : Finset κ) {w : κ → ι → Ray → ℂ} {K : κ → ℝ}
    (h : ∀ i ∈ V,Pin J S ξ (w i) (K i)) :
    Pin J S ξ (∑ i ∈ V, w i) (∑ i ∈ V,K i) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    simpa using! (constant (J:=J) (S:=S) (ξ:=ξ) 0)
  | @insert i V hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun k hk => h k (mem_insert_of_mem hk)))

theorem limit {w : ℕ → ι → Ray → ℂ} {K : ℕ → ℝ}
    (h : ∀ n,Pin J S ξ (w n) (K n)) (hK : Tendsto K atTop (nhds A))
    (he : ∀ j ∈ J,∀ x ∈ S,Tendsto (fun n => w n j x) atTop (nhds (f j x))) :
    Pin J S ξ f A := by
  refine ⟨ge_of_tendsto hK (Eventually.of_forall fun n => (h n).1),
    fun F B hB hc b hb => ?_⟩
  refine le_of_tendsto_of_tendsto' ?_ (tendsto_const_nhds.mul hK)
    (fun n => (h n).2 F B hB hc b hb)
  unfold traceL
  refine tendsto_finsetSum J fun j hj => Tendsto.norm ?_
  refine tendsto_finsetSum S fun x hx => ?_
  exact (tendsto_const_nhds.mul (he j hj x hx)).mul tendsto_const_nhds

theorem exp (h : Pin J S ξ f A) :
    Pin J S ξ (fun j x => Complex.exp (f j x)) (Real.exp A) := by
  let w := fun n : ℕ => (f^n)*(fun (_ : ι) (_ : Ray) => (n.factorial:ℂ)⁻¹)
  have hw (n : ℕ) : Pin J S ξ (w n) (A^n/(n.factorial:ℝ)) := by
    have h' := (h.pow n).mul (constant (n.factorial:ℂ)⁻¹)
    rw [norm_inv,Complex.norm_natCast,←div_eq_mul_inv] at h'
    exact h'
  refine limit (w:=fun n => ∑ i ∈ range n,w i)
    (K:=fun n => ∑ i ∈ range n,A^i/(i.factorial:ℝ))
    (fun n => sum (range n) (fun i _ => hw i)) ?_ ?_
  · rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp A).tendsto_sum_nat
  intro j _ x _
  simp only [w,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,←div_eq_mul_inv,Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (f j x)).tendsto_sum_nat


theorem geometric (h : Pin J S ξ f (1/2))
    (hle : ∀ j ∈ J,∀ x ∈ S, ‖f j x‖ ≤ 1/2) :
    Pin J S ξ (fun j x => (1-f j x)⁻¹) 2 := by
  refine limit (w:=fun n => ∑ i ∈ range n,f^i)
    (K:=fun n => ∑ i ∈ range n,(1/2:ℝ)^i)
    (fun n => sum (range n) (fun i _ => h.pow i)) ?_ ?_
  · convert (hasSum_geometric_of_norm_lt_one
        (by norm_num : ‖(1/2:ℝ)‖ < 1)).tendsto_sum_nat using 2
    norm_num
  intro j hj x hx
  simp only [Finset.sum_apply,Pi.pow_apply]
  exact (hasSum_geometric_of_norm_lt_one
    ((hle j hj x hx).trans_lt (by norm_num))).tendsto_sum_nat

theorem real_rank (a : ι → ℝ) (b : ℕ → Ray → ℝ) (hA : 0≤A) (hD : 0<D)
    (ha : ∀ j ∈ J, |a j| ≤ A) (hb : ∀ i,∀ x ∈ S, |b i x| ≤ D) :
    Pin J S ξ (fun j x => ((a j*b (ξ j) x : ℝ):ℂ)) (A*D) := by
  have h1 : Pin J S ξ (fun j _ => ((a j*D:ℝ):ℂ)) (A*D) := by
    refine scalar _ (by positivity) (fun j hj => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right (ha j hj) hD.le
  have h2 : Pin J S ξ (fun j x => ((b (ξ j) x/D:ℝ):ℂ)) 1 := by
    refine column (fun i x => ((b i x/D:ℝ):ℂ)) ?_
    intro i x hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hD,div_le_one hD]
    exact hb i x hx
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr (fun j _ x _ => ?_)
  simp only [Pi.mul_apply,←Complex.ofReal_mul]
  congr 1
  field_simp

theorem phased {r : ι → Ray → ℝ} (h : Pin J S ξ (fun j x => (r j x : ℂ)) A) :
    Pin J S ξ (fun j x => e (r j x)) (Real.exp (8*A)) := by
  have hc : Pin J S ξ (fun _ _ => (2:ℂ)*Real.pi*Complex.I) 8 := by
    refine (constant _).mono ?_
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
    linarith only [Real.pi_lt_four]
  refine (hc.mul h).exp.congr (fun j _ x _ => ?_)
  simp only [Pi.mul_apply,e]
  congr 1;ring

end Pin

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayPanel3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


variable {ι : Type*}
def layerCount2 {κ : Type*} [DecidableEq κ] (J : Finset ι) (ξ : ι → κ) (v : κ) :=
  ((J.filter (fun j => ξ j=v)).card : ℝ)

def repeats {κ : Type*} [DecidableEq κ] (J : Finset ι) (T : Finset κ) (ξ : ι → κ) :=
  ∑ v ∈ T,(layerCount2 J ξ v)^2

theorem sampling_4 {κ : Type*} [DecidableEq κ] {J : Finset ι} {T : Finset κ}
    {ξ : ι → κ} {f : ι → ℝ} {W : κ → ℝ} (hξ : ∀ j ∈ J, ξ j ∈ T)
    (h : ∀ j ∈ J, (f j)^4 ≤ W (ξ j)) (hw : ∀ i ∈ T, 0 ≤ W i) :
    (∑ j ∈ J,f j)^4 ≤ (J.card:ℝ)^2 * repeats J T ξ * ∑ i ∈ T,W i := by
  have h1 : (∑ j ∈ J,f j)^2 ≤ J.card * ∑ j ∈ J, (f j)^2 := by
    simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) f
  have h2 : (∑ j ∈ J,(f j)^2) ≤ ∑ i ∈ T,layerCount2 J ξ i*Real.sqrt (W i) := by
    refine le_trans (b:=∑ j ∈ J,Real.sqrt (W (ξ j))) ?_ (le_of_eq ?_)
    · exact sum_le_sum (s:=J) (g:=fun j => Real.sqrt (W (ξ j))) fun j hj =>
        Real.le_sqrt_of_sq_le ((show ((f j)^2)^2=(f j)^4 by ring).le.trans (h j hj))
    rw [←sum_fiberwise_of_maps_to hξ (fun j => Real.sqrt (W (ξ j)))]
    refine sum_congr rfl fun i _ => ?_
    unfold layerCount2
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have h3 := sum_mul_sq_le_sq_mul_sq T (layerCount2 J ξ) (fun i => Real.sqrt (W i))
  rw [show (∑ i ∈ T,(Real.sqrt (W i))^2) = ∑ i ∈ T,W i from
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)] at h3
  calc
    _ = ((∑ j ∈ J, f j)^2)^2 := by ring
    _ ≤ (J.card * ∑ j ∈ J,(f j)^2)^2 := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ (J.card:ℝ)^2 * (repeats J T ξ * ∑ i ∈ T,W i) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) h2 2).trans h3) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

def sampleGrid (C Z : ℕ) := Icc 1 C ×ˢ Icc 1 Z
def rowFrequency (ξ η : ι → ℕ) := fun j => (ξ j,η j)

def sampleBound (J : Finset ι) (ξ η : ι → ℕ) (M L C Z : ℕ) :=
  (J.card:ℝ)^2 * repeats J (sampleGrid C Z) (rowFrequency ξ η) *
    (((2*M+1:ℕ):ℝ)*((2*L+1:ℕ):ℝ)*(60000000*C*Z*(M:ℝ)^4*(rayLogs M C)^4))

structure Panel (J : Finset ι) (S : Finset Ray) (ξ η : ι → ℕ)
    (M L C Z : ℕ) (B : ℝ) : Prop where
  hm : 1 ≤ M
  hl : 1 ≤ L
  hml : L ≤ M
  hc : M^2 ≤ C
  hz : 1 ≤ Z
  hy : M*L^2 ≤ Z
  hb : ∀ x ∈ S, RayBox M L x
  hξ : ∀ j ∈ J, ξ j ∈ Icc 1 C
  hη : ∀ j ∈ J, η j ∈ Icc 1 Z
  hB : 0 ≤ B
  cap : sampleBound J ξ η M L C Z ≤ B^4

def basicRay (M L C : ℕ) (ξ η j k : ι → ℕ) (i : ι) (x : Ray) :=
  e (η i*tilt M L (grid C (ξ i)) x) * hRay (grid (2*M+1) (j i)) (grid (2*L+1) (k i)) x

theorem Panel.discrete {J : Finset ι} {S : Finset Ray} {M L C Z : ℕ}
    {ξ η j k : ι → ℕ} {B : ℝ} (p : Panel J S ξ η M L C Z B)
    (hj : ∀ i ∈ J, j i < 2*M+1) (hk : ∀ i ∈ J, k i < 2*L+1) :
    ColumnCap J S ξ (basicRay M L C ξ η j k) B := by
  intro b hb
  let F := fun i x => basicRay M L C ξ η j k i x * b (ξ i) x
  let G := fun v : ℕ × ℕ => fun a d : ℕ =>
    aperture S (rayColumn M L (grid C v.1) (b v.1) v.2) (grid (2*M+1) a) (grid (2*L+1) d)
  let W := fun v => ∑ a ∈ range (2*M+1), ∑ d ∈ range (2*L+1), ‖G v a d‖^4
  have h0 (i : ι) (hi : i ∈ J) : rowFrequency ξ η i ∈ sampleGrid C Z :=
    mem_product.mpr ⟨p.hξ i hi,p.hη i hi⟩
  have h1 (i : ι) (hi : i ∈ J) : ‖∑ x ∈ S,F i x‖^4 ≤ W (rowFrequency ξ η i) := by
    have he : (∑ x ∈ S,F i x)=G (rowFrequency ξ η i) (j i) (k i) := by
      apply sum_congr rfl
      intro x _
      simp only [F,basicRay,rowFrequency,rayColumn]
      ring
    rw [he]
    exact (single_le_sum (f:=fun d => ‖G (rowFrequency ξ η i) (j i) d‖^4)
      (fun _ _ => by positivity) (mem_range.mpr (hk i hi))).trans
      (single_le_sum (f:=fun a => ∑ d ∈ range (2*L+1), ‖G (rowFrequency ξ η i) a d‖^4)
        (fun _ _ => by positivity) (mem_range.mpr (hj i hi)))
  have h2 : ∑ v ∈ sampleGrid C Z,W v=rayColumnMass S (2*M+1) (2*L+1) C Z M L b := by
    rw [sampleGrid,sum_product];rfl
  have hs := sampling_4 (f:=fun i => ‖∑ x ∈ S,F i x‖) h0 h1
    (fun _ _ => by unfold W;positivity)
  rw [h2] at hs
  apply le_of_pow_le_pow_left₀ (by decide : 4≠(0:ℕ)) p.hB
  refine hs.trans (le_trans ?_ p.cap)
  exact mul_le_mul_of_nonneg_left
    (reciprocal_pencil_fourth p.hm p.hc p.hz p.hy p.hb (fun i _ => hb i))
    (by unfold repeats;positivity)


def gridIndex (q : ℕ) (x : ℝ) := ⌊(q:ℝ)*Int.fract x⌋₊
def gridResid (q : ℕ) (x : ℝ) := Int.fract x-grid q (gridIndex q x)

theorem gridIndex_bound {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    gridIndex q x < q ∧ |gridResid q x| ≤ 1/(q:ℝ) := by
  have hq0 : (0:ℝ)<q := by positivity
  have h1 : (gridIndex q x:ℝ) ≤ q*Int.fract x := Nat.floor_le (mul_nonneg hq0.le (Int.fract_nonneg _))
  have h2 : (q:ℝ)*Int.fract x < gridIndex q x+1 := Nat.lt_floor_add_one _
  have h3 : (q:ℝ)*Int.fract x < q := mul_lt_of_lt_one_right hq0 (Int.fract_lt_one _)
  refine ⟨by exact_mod_cast h1.trans_lt h3,?_⟩
  unfold gridResid grid
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add,←sub_le_iff_le_add]
    field_simp;linarith
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hq0]
    linarith

theorem horizontal_fract (x : Ray) (α β : ℝ) :
    hRay (Int.fract α) (Int.fract β) x = hRay α β x := by
  have h (k : ℤ) : e (k:ℝ) = 1 := by
    simp only [e,Complex.ofReal_intCast]
    rw [show 2 * (Real.pi:ℂ) * (k:ℂ) * Complex.I = (k:ℂ) * (2*Real.pi*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  let k := x.1*⌊α⌋ + x.2*⌊β⌋
  have he : (x.1:ℝ)*α+x.2*β=x.1*Int.fract α+x.2*Int.fract β+k := by
    unfold k Int.fract
    push_cast;ring
  rw [hRay,hRay,he,e_add _ (k:ℝ),h k,mul_one]

def HorizontalCap (J : Finset ι) (S : Finset Ray) (ξ : ι → ℕ) (F : ι → Ray → ℂ) (B : ℝ) :=
  ∀ α β : ι → ℝ, ColumnCap J S ξ (fun i x => F i x*hRay (α i) (β i) x) B

theorem Panel.horizontal {J : Finset ι} {S : Finset Ray} {M L C Z : ℕ}
    {ξ η : ι → ℕ} {B : ℝ} (p : Panel J S ξ η M L C Z B) :
    HorizontalCap J S ξ (fun i x => e (η i*tilt M L (grid C (ξ i)) x)) (B*Real.exp 16) := by
  intro α β
  let j := fun i => gridIndex (2*M+1) (α i)
  let k := fun i => gridIndex (2*L+1) (β i)
  have hj (i : ι) := gridIndex_bound (by omega : 1 ≤ 2*M+1) (α i)
  have hk (i : ι) := gridIndex_bound (by omega : 1 ≤ 2*L+1) (β i)
  have h0 := p.discrete (j:=j) (k:=k) (fun i _ => (hj i).1) (fun i _ => (hk i).1)
  let s := fun i => gridResid (2*M+1) (α i)
  let t := fun i => gridResid (2*L+1) (β i)
  have hm : (0:ℝ) < M := by exact_mod_cast p.hm
  have hl : (0:ℝ) < L := by exact_mod_cast p.hl
  have hs : Pin J S ξ (fun i x => ((s i * x.1:ℝ):ℂ)) 1 := by
    refine (Pin.real_rank (J:=J) (S:=S) (ξ:=ξ) s (fun _ x => (x.1:ℝ))
      (by positivity : (0:ℝ)≤1/(2*(M:ℝ)+1)) hm
      (fun i _ => by simpa [s] using (hj i).2) (fun _ x hx => ?_)).mono ?_
    · rw [abs_of_nonneg ((by positivity : (0:ℝ) ≤ M/8).trans (p.hb x hx).lo)]
      exact (p.hb x hx).hi
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith
  have ht : Pin J S ξ (fun i x => ((t i * x.2:ℝ):ℂ)) 1 := by
    refine (Pin.real_rank (J:=J) (S:=S) (ξ:=ξ) t (fun _ x => (x.2:ℝ))
      (by positivity : (0:ℝ)≤1/(2*(L:ℝ)+1)) hl
      (fun i _ => by simpa [t] using (hk i).2) (fun _ x hx => ?_)).mono ?_
    · rw [abs_of_nonneg (p.hb x hx).bot]
      exact (p.hb x hx).top
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith
  have he : Pin J S ξ (fun i x => ((s i*x.1+t i*x.2:ℝ):ℂ)) 2 := by
    refine ((hs.add ht).mono (by norm_num : (1:ℝ)+1≤2)).congr ?_
    intro i _ x _
    simp only [Pi.add_apply,Complex.ofReal_add]
  have hp := he.phased
  rw [show (8:ℝ)*2=16 by norm_num] at hp
  have eq : (fun i x => e (η i*tilt M L (grid C (ξ i)) x)*hRay (α i) (β i) x) =
      basicRay M L C ξ η j k * (fun i x => e (s i*x.1+t i*x.2)) := by
    funext i x
    rw [←horizontal_fract]
    simp only [Pi.mul_apply,basicRay,mul_assoc]
    congr 1
    rw [hRay,hRay,←e_add]
    congr 1
    unfold s t gridResid j k
    ring
  rw [eq]
  exact hp.2 _ _ p.hB h0

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayTilt2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


variable {ι : Type*} {J : Finset ι} {S : Finset Ray} {ξ η : ι → ℕ}
  {M L C Z : ℕ} {B A : ℝ} {f g : ι → Ray → ℂ}

theorem HorizontalCap.congr (h : HorizontalCap J S ξ f B)
    (he : ∀ i ∈ J, ∀ x ∈ S, f i x=g i x) : HorizontalCap J S ξ g B := by
  intro α β b hb
  refine le_trans (le_of_eq ?_) (h α β b hb)
  apply sum_congr rfl
  intro i hi
  congr 1
  exact sum_congr rfl fun x hx => by dsimp only;rw [he i hi x hx]

theorem HorizontalCap.pin (h : HorizontalCap J S ξ f B) (hB : 0≤B) (hp : Pin J S ξ g A) :
    HorizontalCap J S ξ (f*g) (B*A) := by
  intro α β
  have he : (fun i x => (f*g) i x*hRay (α i) (β i) x) =
      (fun i x => f i x*hRay (α i) (β i) x)*g := by
    funext i x
    simp only [Pi.mul_apply];ring
  rw [he]
  exact hp.2 _ _ hB (h α β)

theorem tilt_ratio {m l c : ℝ} {x : Ray} (h : RayBox m l x) (hc : 0 ≤ c) :
    |(x.2:ℝ)/baseLine c x| ≤ 8*l/m := by
  have hl := h.hv
  have hm := hl.trans_le h.hvu
  have h0 : m/8 ≤ baseLine c x :=
    h.lo.trans (le_add_of_nonneg_right (mul_nonneg hc h.bot))
  rw [abs_of_nonneg (div_nonneg h.bot ((by positivity : 0≤ m/8).trans h0))]
  exact (div_le_div₀ hl.le h.top (by positivity) h0).trans_eq (by ring)

theorem tilt_ratio_id {m l c t : ℝ} {x : Ray}
    (h : RayBox m l x) (hc : 0 ≤ c) (ht : 0 ≤ t) (d e : ℝ) :
    let R := (c-t)*((x.2:ℝ)/baseLine c x)
    d*tilt m l t x - e*tilt m l c x =
      ((d-e)+e*R)*tilt m l c x * (1-R)⁻¹ := by
  intro R
  have hl := h.hv
  have hm := hl.trans_le h.hvu
  have h0 : 0<baseLine c x :=
    lt_of_lt_of_le (by positivity : 0< m/8) (h.lo.trans (le_add_of_nonneg_right (mul_nonneg hc h.bot)))
  have h1 : 0<baseLine t x :=
    lt_of_lt_of_le (by positivity : 0< m/8) (h.lo.trans (le_add_of_nonneg_right (mul_nonneg ht h.bot)))
  have he : 1-R=baseLine t x/baseLine c x := by
    unfold R
    field_simp
    unfold baseLine;ring
  rw [he]
  unfold R tilt bend
  field_simp
  unfold baseLine
  ring

theorem Panel.pencil (p : Panel J S ξ η M L C Z B) (hC : 16≤C)
    (hs : Z*L ≤ M*C) {c d : ι → ℝ}
    (hc : ∀ i ∈ J, 0≤c i)
    (hgc : ∀ i ∈ J, |grid C (ξ i)-c i| ≤ 1/(C:ℝ))
    (hd : ∀ i ∈ J, |d i-η i| ≤ 1) :
    HorizontalCap J S ξ (fun i x => e (d i * tilt M L (c i) x)) (B*Real.exp 160) := by
  have hm : (0:ℝ)<M := by exact_mod_cast p.hm
  have hl : (0:ℝ)<L := by exact_mod_cast p.hl
  have hml : (L:ℝ) ≤ M := by exact_mod_cast p.hml
  have hc16 : (16:ℝ)≤C := by exact_mod_cast hC
  have hc0 : (0:ℝ)<C := by positivity
  have hs' : (Z:ℝ)*L ≤ M*(C:ℝ) := by exact_mod_cast hs
  let a := fun i => grid C (ξ i)-c i
  let b := fun j (x : Ray) => (x.2:ℝ)/baseLine (grid C j) x
  let R := fun i x => a i * b (ξ i) x
  let F := fun i x => ((R i x : ℝ):ℂ)
  have hb (j : ℕ) (x : Ray) (hx : x ∈ S) : |b j x| ≤ 8*(L:ℝ)/M :=
    tilt_ratio (p.hb x hx) (by unfold grid;positivity)
  have hsmall : (1/(C:ℝ))*(8*L/M) ≤ 1/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hc16 hm.le,hml]
  have hr : Pin J S ξ F (1/(C:ℝ)*(8*L/M)) :=
    Pin.real_rank a b (by positivity) (by positivity) hgc hb
  have hrg : Pin J S ξ (fun i x => (1-F i x)⁻¹) 2 := by
    refine (hr.mono hsmall).geometric (fun i hi x hx => ?_)
    change ‖((a i*b (ξ i) x:ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hgc i hi) (hb _ _ hx) (abs_nonneg _) (by positivity)).trans hsmall
  have hd1 : Pin J S ξ (fun i _ => ((d i-η i:ℝ):ℂ)) 1 := by
    refine Pin.scalar _ zero_le_one (fun i hi => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hd i hi
  have he1 : Pin J S ξ (fun i _ => (η i:ℂ)) Z := by
    refine Pin.scalar _ (by positivity) (fun i hi => ?_)
    rw [Complex.norm_natCast]
    exact Nat.cast_le.mpr (mem_Icc.mp (p.hη i hi)).2
  have her := (he1.mul hr).mono (show (Z:ℝ)*(1/C*(8*L/M)) ≤ 8 by
    field_simp;linarith only [hs'])
  have ht : Pin J S ξ (fun i x => (tilt M L (grid C (ξ i)) x:ℂ)) 1 := by
    let w := fun j (x : Ray) => (tilt M L (min 1 (grid C j)) x:ℂ)
    have h0 : Pin J S ξ (fun i => w (ξ i)) 1 := by
      refine Pin.column w (fun j x hx => ?_)
      obtain ⟨_,_,h1,h2⟩ := (p.hb x hx).bound (le_min zero_le_one
        (by unfold grid;positivity)) (min_le_left 1 (grid C j))
      unfold w
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1]
      exact h2.trans (by norm_num)
    refine h0.congr (fun i hi x _ => ?_)
    unfold w
    rw [min_eq_right (grid_Icc_unit (p.hξ i hi)).2]
  have hpin : Pin J S ξ (fun i x =>
      ((d i*tilt M L (c i) x-η i*tilt M L (grid C (ξ i)) x:ℝ):ℂ)) 18 := by
    refine ((((hd1.add her).mul ht).mul hrg).mono
      (show ((1:ℝ)+8)*1*2≤18 by norm_num)).congr ?_
    intro i hi x hx
    rw [tilt_ratio_id (p.hb x hx) (grid_Icc_unit (p.hξ i hi)).1 (hc i hi)]
    simp only [Pi.mul_apply,Pi.add_apply,F,R,a,b]
    push_cast
    ring
  have hres := p.horizontal.pin (by have := p.hB;positivity) hpin.phased
  rw [mul_assoc,←Real.exp_add,show (16:ℝ)+8*18=160 by norm_num] at hres
  refine hres.congr (fun i _ x _ => ?_)
  simp only [Pi.mul_apply,←e_add,add_sub_cancel]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayGate3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def taperWave (q j : ℕ) := if j=0 then (1:ℝ) else 1/(j:ℝ)+1/((q-j:ℕ):ℝ)

theorem taperWave_pos (q j : ℕ) : 0 ≤ taperWave q j := by
  unfold taperWave;split <;> positivity

theorem taperWave_sum {q : ℕ} (hq : 1≤q) :
    ∑ j ∈ range q,taperWave q j ≤ 3*(1+Real.log q) := by
  have hsplit : range q = insert 0 (Ioo 0 q) := by
    ext j
    simp only [mem_range,mem_insert,mem_Ioo]
    omega
  have hrev : (∑ j ∈ Ioo 0 q, 1 / ((q-j:ℕ):ℝ)) = ∑ j ∈ Ioo 0 q, 1 / (j:ℝ) := by
    refine Finset.sum_bij (fun j _ => q-j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      simp only [Finset.mem_Ioo] at hj ⊢
      omega
    · intro i hi j hj h
      simp only [Finset.mem_Ioo] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      exact ⟨q-j,Finset.mem_Ioo.mpr (by omega),by omega⟩
  have hlog : (∑ j ∈ Ioo 0 q, 1 / (j:ℝ)) ≤ 1 + Real.log q := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)).trans (sum_Icc_inv_le q hq)
    intro i hi
    simp only [mem_Ioo,mem_Icc] at hi ⊢
    omega
  rw [hsplit,sum_insert (by simp),show taperWave q 0=1 by simp [taperWave]]
  have he : ∑ j ∈ Ioo 0 q,taperWave q j =
      ∑ j ∈ Ioo 0 q, (1/(j:ℝ)+1/((q-j:ℕ):ℝ)) :=
    sum_congr rfl fun j hj => by rw [taperWave,ite_eq_right (mem_Ioo.mp hj).1.ne']
  rw [he,sum_add_distrib,hrev]
  linarith only [hlog,Real.log_nonneg (by exact_mod_cast hq : (1:ℝ)≤q)]

theorem taperWave_le {q j K : ℕ} (hj : j < q) (hk : K ≤ q) :
    ‖star (wave K q j)/(q:ℂ)‖ ≤ taperWave q j := by
  have hq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [norm_div,norm_star,Complex.norm_natCast,taperWave]
  split
  next h =>
    rw [div_le_one hq]
    exact (norm_sum_le _ _).trans (by simpa [ph,norm_e,nsmul_eq_mul] using
      (show (K:ℝ)≤q by exact_mod_cast hk))
  next h =>
    have hj0 : 0<j := by omega
    have h1 : (0:ℝ)<j := by positivity
    have h2 : (0:ℝ)<((q-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have he := kernel_bound K q j hj0 hj
    rw [div_le_iff₀ hq]
    apply le_of_sq_le_sq _ (by positivity)
    refine he.trans ?_
    have hx : 0 ≤ (1/(j:ℝ))*(1/((q-j:ℕ):ℝ)) := by positivity
    rw [mul_pow,mul_comm _ ((q:ℝ)^2)]
    calc
      _ = (q:ℝ)^2*((1/(j:ℝ)^2+1/((q-j:ℕ):ℝ)^2)/4) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [add_sq,div_pow,div_pow,one_pow]
        linarith only [hx,show 0≤1/(j:ℝ)^2 by positivity,show 0≤1/((q-j:ℕ):ℝ)^2 by positivity]

theorem hard_gate {q K m : ℕ} (hm : m<q) (hk : K ≤ q) :
    (if m<K then (1:ℂ) else 0) =
      ∑ j ∈ range q, ph q m j * (star (wave K q j)/(q:ℂ)) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast (show q≠0 by omega)
  simp_rw [←mul_div_assoc,wave,star_sum,mul_sum]
  rw [←sum_div,sum_comm]
  have he : (∑ i ∈ range K,∑ j ∈ range q,ph q m j*star (ph q i j)) =
      ∑ i ∈ range K,if m=i then (q:ℂ) else 0 :=
    sum_congr rfl fun i hi => ph_pair _ _ _ hm ((mem_range.mp hi).trans_le hk)
  rw [he,sum_ite_eq]
  simp only [mem_range]
  split <;> simp [hq]

variable {ι : Type*} {J : Finset ι} {S : Finset Ray} {ξ : ι → ℕ}
  {M L C Z : ℕ} {B A : ℝ} {f g : ι → Ray → ℂ}

theorem HorizontalCap.phase (h : HorizontalCap J S ξ f B) (a b : ι → ℝ) :
    HorizontalCap J S ξ (fun i x => f i x*hRay (a i) (b i) x) B := by
  intro α β
  have he : (fun i x => f i x*hRay (a i) (b i) x*hRay (α i) (β i) x) =
      (fun i x => f i x*hRay (a i+α i) (b i+β i) x) := by
    funext i x
    rw [hRay,hRay,hRay,mul_assoc,←e_add];congr 2;ring
  rw [he]
  exact h (a+α) (b+β)

theorem HorizontalCap.sum {κ : Type*} (I : Finset κ) {w : κ → ι → Ray → ℂ} {K : κ → ℝ}
    (h : ∀ i ∈ I,HorizontalCap J S ξ (w i) (K i)) :
    HorizontalCap J S ξ (fun i x => ∑ j ∈ I,w j i x) (∑ j ∈ I,K j) := by
  intro α β b hb
  refine le_trans ?_ (sum_le_sum (s:=I) (fun j hj => h j hj α β b hb))
  unfold traceL
  rw [sum_comm (s:=I)]
  refine sum_le_sum fun i _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  exact norm_sum_le _ _

theorem HorizontalCap.multiphase {κ : Type*} (I : Finset κ)
    (a b : κ → ι → ℝ) (r : κ → ι → ℂ) (W : κ → ℝ)
    (h : HorizontalCap J S ξ f B) (hB : 0≤B)
    (hw : ∀ j ∈ I,0 ≤ W j) (hr : ∀ j ∈ I,∀ i ∈ J,‖r j i‖ ≤ W j)
    (he : ∀ i ∈ J,∀ x ∈ S,g i x=f i x*∑ j ∈ I,hRay (a j i) (b j i) x*r j i) :
    HorizontalCap J S ξ g (B*∑ j ∈ I,W j) := by
  rw [mul_sum]
  have hh := HorizontalCap.sum (J:=J) (S:=S) (ξ:=ξ) I
    (w:=fun j => (fun i x => f i x*hRay (a j i) (b j i) x)*(fun i (_:Ray) => r j i))
    (K:=fun j => B*W j)
    (fun j hj => (h.phase (a j) (b j)).pin hB (Pin.scalar _ (hw j hj) (hr j hj)))
  refine hh.congr (fun i hi x hx => ?_)
  rw [he _ hi _ hx,mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Pi.mul_apply,mul_assoc]


def clipRay (P : ι → Ray → Prop) (f : ι → Ray → ℂ) : ι → Ray → ℂ :=
  letI := Classical.propDecidable
  fun i x => if P i x then f i x else 0

def linearGate (J : Finset ι) (S : Finset Ray) (P : ι → Ray → Prop) (q : ℕ) :=
  ∃ (a b t : ι → ℝ) (m : ι → Ray → ℕ) (K : ι → ℕ),
    ∀ i ∈ J, ∀ x ∈ S, m i x < q ∧ K i ≤ q ∧ (P i x ↔ m i x < K i) ∧
    (m i x:ℝ)=a i*x.1+b i*x.2+t i

theorem HorizontalCap.mono (h : HorizontalCap J S ξ f B) (hBA : B ≤ A) :
    HorizontalCap J S ξ f A := fun α β b hb => (h α β b hb).trans hBA

theorem gate_rotate {q j m k : ℕ} {a b t : ℝ} {x : Ray}
    (hlin : (m:ℝ) = a*x.1+b*x.2+t) (hk : k≤q) :
    ph q m j*(star (wave k q j)/(q:ℂ)) =
      hRay (a*grid q j) (b*grid q j) x *
      (e (t*grid q j)*(star (wave (min k q) q j)/(q:ℂ))) := by
  rw [min_eq_left hk,←mul_assoc,hRay,←e_add,ph,hlin,
    show (a*x.1+b*x.2+t)*grid q j =
      (x.1:ℝ)*(a*grid q j)+x.2*(b*grid q j)+t*grid q j by ring]

set_option maxHeartbeats 500000 in
theorem HorizontalCap.clip {P : ι → Ray → Prop} {q : ℕ}
    (h : HorizontalCap J S ξ f B) (hB : 0≤B) (hq : 1≤q)
    (hg : linearGate J S P q) :
    HorizontalCap J S ξ (clipRay P f) (B*(3*(1+Real.log q))) := by
  classical
  obtain ⟨a,b,t,m,K,hg⟩ := hg
  let z := fun j i => e (t i*grid q j) * (star (wave (min (K i) q) q j)/(q:ℂ))
  refine HorizontalCap.mono ?_ (mul_le_mul_of_nonneg_left (taperWave_sum hq) hB)
  refine h.multiphase (range q) (fun j i => a i*grid q j) (fun j i => b i*grid q j)
    z (taperWave q) hB (fun j _ => taperWave_pos _ _) ?_ ?_
  · intro j hj i _
    unfold z
    rw [norm_mul,norm_e,one_mul]
    exact taperWave_le (mem_range.mp hj) (min_le_right _ _)
  intro i hi x hx
  obtain ⟨hm,hk,he,hlin⟩ := hg i hi x hx
  have hh : clipRay P f i x=f i x*(if m i x<K i then 1 else 0) := by
    simp [clipRay,he,mul_ite]
  rw [hh,hard_gate hm hk]
  exact congrArg (fun v => f i x*v) (sum_congr rfl (fun j _ => gate_rotate hlin hk))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RayCrop3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


variable {ι : Type*} {J : Finset ι} {S : Finset Ray} {ξ : ι → ℕ}
  {M L C Z : ℕ} {B A : ℝ} {f g : ι → Ray → ℂ}

def halfPlane (J : Finset ι) (S : Finset Ray) (P : ι → Ray → Prop) (R : ℕ) :=
  ∃ a b t : ι → ℤ, ∀ i ∈ J, ∀ x ∈ S,
    (a i*x.1+b i*x.2+t i).natAbs ≤ R ∧
    (P i x ↔ 0≤a i*x.1+b i*x.2+t i)

theorem halfPlane.gate {P : ι → Ray → Prop} {R : ℕ} (h : halfPlane J S P R) :
    linearGate J S P (2*R+1) := by
  obtain ⟨a,b,t,h⟩ := h
  refine ⟨fun i => -(a i:ℝ),fun i => -(b i:ℝ),fun i => (R:ℝ)-t i,
    fun i x => ((R:ℤ)-(a i*x.1+b i*x.2+t i)).toNat,fun _ => R+1,?_⟩
  intro i hi x hx
  obtain ⟨h1,h2⟩ := h i hi x hx
  dsimp only
  have h0 : 0≤(R:ℤ)-(a i*x.1+b i*x.2+t i) := by omega
  refine ⟨by omega,by omega,by rw [h2];omega,?_⟩
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0≤(R:ℤ)-(a i*x.1+b i*x.2+t i))]
  push_cast;ring

theorem clip_join (P Q : ι → Ray → Prop) (f : ι → Ray → ℂ) :
    clipRay P (clipRay Q f)=clipRay (fun i x => P i x ∧ Q i x) f := by
  classical
  funext i x
  unfold clipRay
  split_ifs <;> tauto

def cropRate (R : ℕ) := 3*(1+Real.log ((2*R+1:ℕ):ℝ))

theorem cropRate_one (R : ℕ) : 1 ≤ cropRate R := by
  have h := Real.log_nonneg (by exact_mod_cast (show 1≤2*R+1 by omega) : (1:ℝ)≤(2*R+1:ℕ))
  unfold cropRate
  linarith

theorem HorizontalCap.half {P : ι → Ray → Prop} {R : ℕ}
    (h : HorizontalCap J S ξ f B) (hB : 0≤B) (hp : halfPlane J S P R) :
    HorizontalCap J S ξ (clipRay P f) (B*cropRate R) :=
  h.clip hB (by omega) hp.gate

theorem HorizontalCap.take_trace (h : HorizontalCap J S ξ f B) :
    traceL J S f ≤ B := by
  have h0 := h (fun _ => 0) (fun _ => 0) (fun _ _ => 1) (by simp)
  simpa only [hRay,mul_zero,zero_add,show e 0=1 by simp [e],mul_one] using h0

theorem gate_four {m r : ℕ} (hr : r<4) :
    (if m % 4=r then (1:ℂ) else 0) =
      ∑ j ∈ range 4, ph 4 m j*(star (ph 4 r j)/4) := by
  simp_rw [←mul_div_assoc,ph4 m]
  rw [←sum_div,ph_pair 4 (m % 4) r (Nat.mod_lt m (by decide)) hr]
  split <;> norm_num

theorem HorizontalCap.residue {r : ℕ} (hr : r<4)
    (h : HorizontalCap J S ξ f B) (hB : 0≤B)
    (m : ι → Ray → ℕ) (a b : ι → ℝ)
    (hm : ∀ i ∈ J,∀ x ∈ S,(m i x:ℝ)=a i*x.1+b i*x.2) :
    HorizontalCap J S ξ (clipRay (fun i x => m i x % 4=r) f) B := by
  classical
  let w := fun j (_:ι) => star (ph 4 r j)/4
  have hh := h.multiphase (g:=clipRay (fun i x => m i x % 4=r) f) (range 4)
    (fun j i => a i*grid 4 j) (fun j i => b i*grid 4 j)
    w (fun _ => (1:ℝ)/4) hB (fun _ _ => by norm_num)
    (fun j _ _ _ => by unfold w;norm_num [norm_div,norm_star,ph,norm_e])
  rw [show (∑ _j ∈ range 4,(1:ℝ)/4)=1 by norm_num [nsmul_eq_mul],mul_one] at hh
  refine hh (fun i hi x hx => ?_)
  have he : clipRay (fun i x => m i x % 4=r) f i x=f i x*(if m i x % 4=r then 1 else 0) := by
    simp [clipRay,mul_ite]
  rw [he,gate_four hr]
  have hph (j : ℕ) : ph 4 (m i x) j=hRay (a i*grid 4 j) (b i*grid 4 j) x := by
    rw [ph,hRay,hm i hi x hx]
    congr 1;ring
  simp only [hph,w]


theorem HorizontalCap.cuts {κ : Type*} (K : Finset κ) (P : κ → ι → Ray → Prop)
    {R : ℕ} (h : HorizontalCap J S ξ f B) (hB : 0≤B)
    (hp : ∀ j ∈ K,halfPlane J S (P j) R) :
    HorizontalCap J S ξ (clipRay (fun i x => ∀ j ∈ K,P j i x) f) (B*(cropRate R)^K.card) := by
  classical
  have h0 := zero_lt_one.trans_le (cropRate_one R)
  induction K using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact h.congr fun i _ x _ => by simp [clipRay]
  | @insert j K hj ih =>
    have hh := (ih (fun t ht => hp t (mem_insert_of_mem ht))).half (by positivity)
      (hp j (mem_insert_self _ _))
    rw [card_insert_of_notMem hj,pow_succ,←mul_assoc]
    rw [clip_join] at hh
    exact hh.congr fun i _ x _ => by simp [clipRay]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
