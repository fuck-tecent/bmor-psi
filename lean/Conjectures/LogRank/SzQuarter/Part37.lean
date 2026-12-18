import Conjectures.LogRank.SzQuarter.Part36

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.Section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

def trim (S : Finset A) (a : A → I) (i : S) := a i

def part (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (b : S → I) :=
  ∑ a, if b = trim S a then f a * ∏ i ∈ Sᶜ, z i (a i) else 0

def jet (f : (A → I) → ℂ) (S : Finset A) (x : I → ℂ) :=
  part f S (fun _ => x)

lemma part_test (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (g : (S → I) → ℂ) :
    part f S z ⬝ᵥ g = ∑ a, f a * (∏ i ∈ Sᶜ, z i (a i)) * g (trim S a) := by
  simp only [part,dotProduct,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma part_poly (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) (y : I → ℂ) :
    poly (part f S z) y = ∑ a, f a * (∏ i ∈ Sᶜ, z i (a i)) * ∏ i ∈ S, y (a i) := by
  rw [show poly (part f S z) y = (part f S z ⬝ᵥ word y) from rfl,part_test]
  exact sum_congr rfl fun a _ => congrArg _ (prod_coe_sort S (fun i => y (a i)))

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma trim_eq (S : Finset A) (a b : A → I) :
    trim S a = trim S b ↔ ∀ i ∈ S, a i = b i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

def kernel (S : Finset A) (a b : A → I) (z : A → I → ℂ) :=
  (∏ i ∈ S, if a i = b i then (1:ℂ) else 0) *
    ∏ i ∈ Sᶜ, z i (a i) * star (z i (b i))

lemma part_sq (f : (A → I) → ℂ) (S : Finset A) (z : A → I → ℂ) :
    ((cnorm (part f S z)^2:ℝ):ℂ) = ∑ a, ∑ b, f a * star (f b) * kernel S a b z := by
  rw [← cnorm_mul,part_test]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.star_apply,part,star_sum,mul_sum,kernel,prod_boole,← trim_eq]
  refine sum_congr rfl fun b _ => ?_
  split
  · rw [star_mul',star_prod,prod_mul_distrib]
    ring
  · simp

lemma jet_poly (f : (A → I) → ℂ) (S : Finset A) (x y : I → ℂ) :
    poly (jet f S x) y = ∑ a, f a * (∏ i ∈ Sᶜ, x (a i)) * ∏ i ∈ S, y (a i) :=
  part_poly f S (fun _ => x) y

lemma jet_empty (f : (A → I) → ℂ) (x y : I → ℂ) :
    poly (jet f ∅ x) y = poly f x := by
  rw [jet_poly]
  simp [poly,word]

lemma poly_add (f : (A → I) → ℂ) (x y : I → ℂ) :
    poly f (x+y) = ∑ S : Finset A, poly (jet f S x) y := by
  simp only [jet_poly]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [word]
  simp only [Pi.add_apply,add_comm (x _)]
  rw [prod_add,mul_sum]
  simp_rw [sdiff_eq_inter_compl,univ_inter]
  rw [powerset_univ]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Form
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}

open Transport

def form (f : (A → I) → ℂ) (T R : Finset A)
    (z : I → ℂ) (w : Words I R → ℂ) (y : Words I (T∪R)ᶜ → ℂ) :=
  f ⬝ᵥ (fun a => ((∏ i ∈ T, z (a i)) * w (trim R a)) * y (trim (T∪R)ᶜ a))

def divide (I : Type) (T R : Finset A) (a : Words I (T∪R)) : Words I T × Words I R :=
  (fun i => a ⟨i.val,mem_union_left _ i.property⟩, fun i => a ⟨i.val,mem_union_right _ i.property⟩)

omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma divide_injective (I : Type) (T R : Finset A) : Function.Injective (divide I T R) := by
  intro a b h
  funext i
  rcases mem_union.mp i.property with ht|hr
  · exact congrFun (congrArg Prod.fst h) ⟨i.val,ht⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i.val,hr⟩

omit [Fintype A] [DecidableEq I] in
lemma divide_norm {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1) :
    cnorm (pair (word z) w ∘ divide I T R) ≤ 1 := by
  let v : Words I T → ℂ := word z
  have hv : cnorm v ≤ 1 := cprod_one (T:=↥T) (V:=fun _ => I) (v:=fun _ => z) fun _ => hz
  have h₀ : cnorm (pair v w) ≤ 1 := by
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) hw).trans hv
  refine le_trans ?_ h₀
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_sq,cnorm_sq]
  have hh := sum_le_univ_sum_of_nonneg (s:=univ.image (divide I T R))
    (f:=fun x => ‖pair v w x‖^2) (fun _ => sq_nonneg _)
  rwa [sum_image (divide_injective I T R).injOn] at hh

omit [Fintype I] [DecidableEq I] in
lemma divide_value (T R : Finset A) (z : I → ℂ) (w : Words I R → ℂ) (a : A → I) :
    (pair (word z) w ∘ divide I T R) ((cutWords I (T∪R) a).1) =
      (∏ i ∈ T, z (a i)) * w (trim R a) :=
  congrArg (· * w (trim R a)) (prod_coe_sort T (fun i => z (a i)))

omit [DecidableEq I] in
lemma form_norm {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (f : (A → I) → ℂ) (y : Words I (T∪R)ᶜ → ℂ) :
    ‖form f T R z w y‖ ≤ cnorm f * cnorm y := by
  let v := pair (word z) w ∘ divide I T R
  have he (a : A → I) :
      ((∏ i ∈ T, z (a i)) * w (trim R a)) * y (trim (T∪R)ᶜ a) =
        (pair v y ∘ cutWords I (T∪R)) a := by
    rw [← divide_value]
    rfl
  unfold form
  simp_rw [he]
  refine (cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (cnorm_nn f))
  rw [cnorm_comp,cnorm_pair]
  exact mul_le_of_le_one_left (cnorm_nn _) (divide_norm hz hw)

lemma form_coarse {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (F : Matrix (A → I) I ℝ) (v : I → ℝ) (y : Words I (T∪R)ᶜ → ℝ) :
    ‖form (lift (F *ᵥ v)) T R z w (lift y)‖ ≤
      vnorm ((contractY (Words I (T∪R)) y * cutMatrix F (T∪R)) *ᵥ v) := by
  let b := pair (word z) w ∘ divide I T R
  have he := extract_complex F (T∪R) id y v b
  have hi : push (id : Words I (T∪R) → Words I (T∪R)) = 1 := by
    ext x z
    simp [push,Matrix.one_apply,eq_comm]
  rw [extract,hi,Matrix.one_mul] at he
  have ha : form (lift (F *ᵥ v)) T R z w (lift y) =
      lift ((contractY (Words I (T∪R)) y * cutMatrix F (T∪R)) *ᵥ v) ⬝ᵥ b := by
    rw [he,form]
    congr 1
    funext a
    rw [← divide_value]
    rfl
  rw [ha]
  refine (cs _ _).trans ?_
  rw [cnorm_lift]
  exact mul_le_of_le_one_right (vnorm_nn _) (divide_norm hz hw)

omit [DecidableEq I] in
lemma form_parts {z : I → ℂ} {w : Words I R → ℂ}
    {f : (A → I) → ℂ} {y : Words I (T∪R)ᶜ → ℂ} {r : ℝ}
    (h : ∀ b, ‖form f T R z w (lift (axisPart y b))‖ ≤ r) :
    ‖form f T R z w y‖ ≤ 2*r := by
  have he : form f T R z w y = ∑ b, unitPhase b * form f T R z w (lift (axisPart y b)) := by
    simp only [form,dotProduct,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have hh := congrFun (axisPart_sum y) (trim (T ∪ R)ᶜ a)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [← hh,mul_sum,mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,unitPhase_norm,one_mul]
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h true) (h false)

omit [DecidableEq I] in
lemma form_lip {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (f : (A → I) → ℂ) (y y' : Words I (T∪R)ᶜ → ℂ) :
    ‖form f T R z w y‖ ≤ ‖form f T R z w y'‖ + cnorm f * cnorm (y-y') := by
  have he : form f T R z w y - form f T R z w y' = form f T R z w (y-y') := by
    simp only [form,← dotProduct_sub,Pi.sub_apply,mul_sub,Pi.sub_def]
  refine (norm_le_norm_sub_add _ (form f T R z w y')).trans ?_
  rw [he,add_comm]
  exact add_le_add le_rfl (form_norm hz hw _ _)

lemma form_group {δ r : ℝ} {x : X} {y : Words I (T∪R)ᶜ → ℝ} {z : I → ℂ} {w : Words I R → ℂ}
    (h : Disjoint T R)
    (ha : Paired u (extract F (T∪R) (gather (T:=T) u₀ i₀ R) y) δ r x)
    (hy : vnorm y ≤ 1) (hz : Diffuse u F δ z) (hw : cnorm w ≤ 1) :
    ‖form (lift (F *ᵥ u.v x)) T R z w (lift y)‖ ≤ r := by
  let v := fun i => pair z (attach u₀ i₀ w i)
  have hv (i) : cnorm (v i) ≤ 1 := by
    rw [show v i = pair z _ from rfl,cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (attach_unit _ _ _ hw)).trans hz.1
  have he := ha v hv (fun i b => (gather_safe h u₀ i₀ i).mean (gather_inj _ _ _) u₀ hy hz
    (attach_unit _ _ _ hw) b)
  rw [extract_complex] at he
  simp only [v,gather_pair] at he
  exact he

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Five
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

def node : Fin 5 → ℂ := ![0,4,-4,4*Complex.I,-4*Complex.I]

def mass (z : ℂ) : Fin 5 → ℝ :=
  ![1/2 - ‖z‖^2/16,
    1/8 + z.re/8 + ‖z‖^2/64, 1/8 - z.re/8 + ‖z‖^2/64,
    1/8 + z.im/8 + ‖z‖^2/64, 1/8 - z.im/8 + ‖z‖^2/64]

def shifted (z : ℂ) (hz : ‖z‖ ≤ 1) : Law (Fin 5) where
  mass := mass z
  nn := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
    have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
    have hs := pow_le_one₀ (norm_nonneg z) hz (n := 2)
    intro j
    fin_cases j <;> simp only [mass] <;> norm_num <;> linarith [sq_nonneg ‖z‖]
  total := by norm_num [Fin.sum_univ_succ,mass]; ring

def neutral := shifted 0 (by simp)

lemma neutral_full (i : Fin 5) : 0 < neutral i := by
  fin_cases i <;> norm_num [neutral,shifted,mass]

lemma shifted_mean (z : ℂ) (hz : ‖z‖ ≤ 1) : meanC (shifted z hz) node = z := by
  apply Complex.ext <;> norm_num [meanC,node,shifted,mass,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im] <;> ring

lemma shifted_second (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (shifted z hz).E (fun i => ‖node i‖^2) = ‖z‖^2 + 8 := by
  norm_num [Law.E,node,shifted,mass,Fin.sum_univ_succ,norm_mul]
  ring

lemma shifted_cost (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∑ i, (shifted z hz i)^2 / neutral i ≤ exp (‖z‖^2) := by
  have he : ∑ i, (shifted z hz i)^2 / neutral i =
      1 + ‖z‖^2/4 + (‖z‖^2)^2/64 := by
    norm_num [neutral,shifted,mass,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  rw [he]
  have ht := pow_le_one₀ (norm_nonneg z) hz (n := 2)
  nlinarith only [ht,sq_nonneg ‖z‖,add_one_le_exp (‖z‖^2)]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Independence
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

def cost (p q : Law Ω) := ∑ x, p x ^ 2 / q x

lemma cost_nn (p q : Law Ω) : 0 ≤ cost p q :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (q.nn _)

lemma cost_tensor (p q : I → Law Ω) :
    cost (tensor p) (tensor q) = ∏ i, cost (p i) (q i) := by
  simp only [cost,tensor_apply,← prod_pow,← prod_div_distrib]
  rw [← Fintype.prod_sum (fun i x => p i x ^ 2 / q i x)]

lemma cost_samples (I : Type) [Fintype I] [DecidableEq I] (p q : Law Ω) :
    cost (p.samples I) (q.samples I) = cost p q ^ Fintype.card I := by
  rw [← tensor_const,← tensor_const,cost_tensor,prod_const,card_univ]

lemma meanC_im (p : Law Ω) (f : Ω → ℂ) :
    (meanC p f).im = p.E (fun x => (f x).im) := by
  simp only [meanC,Complex.im_sum,Complex.im_ofReal_mul,Law.E]

lemma meanC_tensor_update (p : I → Law Ω) (f : (I → Ω) → ℂ) (i : I) :
    meanC (tensor p) f =
      meanC (tensor p) (fun x => meanC (p i) (fun a => f (Function.update x i a))) := by
  apply Complex.ext
  · simp only [meanC_re]
    exact E_tensor_update p i _
  · simp only [meanC_im]
    exact E_tensor_update p i _

lemma meanC_tensor_coord (p : I → Law Ω) (f : Ω → ℂ) (i : I) :
    meanC (tensor p) (fun x => f (x i)) = meanC (p i) f := by
  rw [meanC_tensor_update p _ i]
  simp only [Function.update_self,meanC_const]

lemma meanC_star (p : Law Ω) (f : Ω → ℂ) :
    meanC p (fun x => star (f x)) = star (meanC p f) := by
  simp only [meanC,star_sum,star_mul',Complex.star_def,Complex.conj_ofReal]

lemma meanC_abs (p : Law Ω) (f : Ω → ℂ) :
    meanC p (fun x => f x * star (f x)) = (p.E (fun x => ‖f x‖^2):ℂ) := by
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,meanC_lift]

lemma meanC_correlation (p : I → Law Ω) (f : Ω → ℂ) (i j : I) (h : i ≠ j) :
    meanC (tensor p) (fun x => f (x i) * star (f (x j))) =
      meanC (p i) f * star (meanC (p j) f) := by
  rw [meanC_tensor_update p _ i]
  simp only [Function.update_self,Function.update_of_ne h.symm,
    meanC_mul_right,meanC_mul_left,meanC_star,meanC_tensor_coord]

lemma meanC_diag (p : I → Law Ω) (f : Ω → ℂ) (x : I → ℂ) (v : ℝ)
    (hm : ∀ i, meanC (p i) f = x i)
    (hs : ∀ i, (p i).E (fun z => ‖f z‖^2) = ‖x i‖^2 + v) (i j : I) :
    meanC (tensor p) (fun z => f (z i) * star (f (z j))) =
      x i * star (x j) + if i = j then (v:ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    rw [meanC_abs,E_tensor_coord p i (fun z => ‖f z‖^2),hs,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_add,ite_eq_left rfl]
  rw [meanC_correlation p f i j h,hm,hm,ite_eq_right h,add_zero]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Average
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}

def average (y : Fin L → Fin 5) := (L:ℂ)⁻¹ * ∑ i, node (y i)

lemma average_mean (z : ℂ) (hz : ‖z‖ ≤ 1) (hL : 0 < L) :
    meanC ((shifted z hz).samples (Fin L)) average = z := by
  unfold average
  rw [← tensor_const,meanC_mul_left,meanC_sum]
  simp only [fun i => meanC_tensor_coord (fun _ : Fin L => shifted z hz) node i,
    shifted_mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hL.ne') _

lemma average_second (z : ℂ) (hz : ‖z‖ ≤ 1) (hL : 0 < L) :
    ((shifted z hz).samples (Fin L)).E (fun y => ‖average y‖^2) =
      ‖z‖^2 + 8/(L:ℝ) := by
  have hh := meanC_diag (fun _ : Fin L => shifted z hz) node (fun _ => z) 8
    (fun _ => shifted_mean _ _) (fun _ => shifted_second _ _)
  apply Complex.ofReal_injective
  rw [← meanC_abs,← tensor_const]
  unfold average
  simp only [star_mul',star_inv₀,star_natCast,star_sum]
  simp_rw [mul_mul_mul_comm ((L:ℂ)⁻¹) _ ((L:ℂ)⁻¹),meanC_mul_left]
  simp only [sum_mul,mul_sum]
  rw [meanC_sum]
  simp_rw [meanC_sum]
  simp_rw [hh]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast]
  have hp : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

abbrev Ball (I : Type) [Fintype I] := {x : I → ℂ // cnorm x ≤ 1}

abbrev Cloud (I : Type) (L : ℕ) := I → Fin L → Fin 5

def point (y : Cloud I L) (i : I) := average (y i)

omit [DecidableEq I] in
lemma ball_le (x : Ball I) (i : I) : ‖x.val i‖ ≤ 1 :=
  (cnorm_coord _ _).trans x.property

def tilt (L : ℕ) (x : Ball I) : Law (Cloud I L) :=
  tensor (fun i => (shifted (x.val i) (ball_le x i)).samples (Fin L))

def base (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) : Law (Cloud I L) :=
  tensor (fun _ => neutral.samples (Fin L))

lemma full_base (x : Cloud I L) : 0 < base I L x :=
  (tensor_pos_iff _ _).mpr (fun _ => full_samples neutral neutral_full _)

lemma tilt_mean (x : Ball I) (hL : 0 < L) (i : I) :
    meanC (tilt L x) (fun z => point z i) = x.val i := by
  unfold point tilt
  rw [meanC_tensor_coord _ average i]
  exact average_mean _ _ hL

lemma tilt_diag (x : Ball I) (hL : 0 < L) (i j : I) :
    meanC (tilt L x) (fun z => point z i * star (point z j)) =
      x.val i * star (x.val j) + if i = j then ((8/(L:ℝ):ℝ):ℂ) else 0 :=
  meanC_diag (fun i => (shifted (x.val i) (ball_le x i)).samples (Fin L)) average x.val _
    (fun _ => average_mean _ _ hL) (fun _ => average_second _ _ hL) i j

lemma cost_tilt (x : Ball I) (L : ℕ) :
    cost (tilt L x) (base I L) ≤ exp L := by
  rw [tilt,base,cost_tensor]
  simp_rw [cost_samples,Fintype.card_fin]
  refine (Finset.prod_le_prod₀ (s := univ) (fun i _ => pow_nonneg (cost_nn (shifted (x.val i) (ball_le _ _)) neutral) L)
    (fun i _ => pow_le_pow_left₀ (cost_nn _ _) (shifted_cost (x.val i) (ball_le _ _)) L)).trans ?_
  rw [prod_pow,← exp_sum,← cnorm_sq,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (cnorm_nn _) x.property))

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Smoothing
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω] [DecidableEq A] [DecidableEq I]
  {L : ℕ}

lemma meanC_partial_product (p : Law Ω) (T : Finset A) (f : A → Ω → ℂ) :
    meanC (p.samples A) (fun z => ∏ i ∈ T, f i (z i)) =
      ∏ i ∈ T, meanC p (f i) := by
  let g i z := if i ∈ T then f i z else 1
  have hh (z : A → Ω) : ∏ i, g i (z i) = ∏ i ∈ T, f i (z i) := by
    simp only [g,← prod_filter,filter_mem_eq_inter,univ_inter]
  have he (i : A) : meanC p (g i) = if i ∈ T then meanC p (f i) else 1 := by
    by_cases h : i ∈ T <;> simp [g,h,meanC_const]
  simpa only [hh,he,← prod_filter,filter_mem_eq_inter,univ_inter] using meanC_product p g

lemma smooth_mean (f : (A → I) → ℂ) (S : Finset A) (x : Ball I)
    (hL : 0 < L) (y : I → ℂ) :
    meanC ((tilt L x).samples A) (fun z => poly (part f S (point ∘ z)) y) =
      poly (jet f S x.val) y := by
  simp only [part_poly,jet_poly,Function.comp_apply]
  rw [meanC_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [meanC_mul_right,meanC_mul_left,
    meanC_partial_product _ _ (fun i z => point z (a i))]
  simp_rw [tilt_mean x hL]

lemma smooth_kernel (S : Finset A) (a b : A → I) (x : Ball I) (hL : 0 < L) :
    meanC ((tilt L x).samples A) (fun z => kernel S a b (point ∘ z)) =
      ∑ T ∈ Sᶜ.powerset, ((8/(L:ℝ):ℝ):ℂ)^T.card * kernel (S ∪ T) a b (fun _ => x.val) := by
  let v : ℂ := (8/(L:ℝ):ℝ)
  let e i := if a i = b i then (1:ℂ) else 0
  let w i := x.val (a i) * star (x.val (b i))
  have hw (i) : meanC (tilt L x) (fun z => point z (a i) * star (point z (b i))) =
      v * e i + w i := by
    rw [tilt_diag x hL]
    simp [v,e,w,mul_ite,add_comm]
  unfold kernel
  simp only [Function.comp_apply]
  rw [meanC_mul_left,meanC_partial_product _ _ (fun i z =>
    point z (a i) * star (point z (b i)))]
  simp_rw [hw]
  rw [prod_add,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hd : Disjoint S T := disjoint_left.mpr fun i hi ht =>
    (mem_compl.mp (mem_powerset.mp hT ht)) hi
  rw [prod_union hd,prod_mul_distrib,prod_const,compl_union,sdiff_eq_inter_compl]
  unfold e v w
  ring

lemma smooth_sq (f : (A → I) → ℂ) (S : Finset A) (x : Ball I) (hL : 0 < L) :
    ((tilt L x).samples A).E (fun z => cnorm (part f S (point ∘ z))^2) =
      ∑ T ∈ Sᶜ.powerset, (8/(L:ℝ))^T.card * cnorm (jet f (S ∪ T) x.val)^2 := by
  apply Complex.ofReal_injective
  rw [← meanC_lift]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow (8/(L:ℝ)),jet]
  simp_rw [part_sq,meanC_sum,meanC_mul_left,smooth_kernel _ _ _ x hL]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.JetBound
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
  {L : ℕ} {f : (A → I) → ℂ} {H B : ℝ} {S : Finset A}

def JetBound (f : (A → I) → ℂ) (H B : ℝ) : Prop :=
  ∀ S : Finset A, S.Nonempty → ∀ x : Ball I, cnorm (jet f S x.val) ≤ H * B^S.card

omit [Fintype A] [DecidableEq A] in
lemma sum_powers (T : Finset A) (r : ℝ) : ∑ U ∈ T.powerset, r^U.card = (r+1)^T.card := by
  simpa only [one_pow,mul_one] using sum_pow_mul_eq_add_pow r 1 T

lemma degree_sum {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : (n:ℝ)*r ≤ 1/2) :
    (r+1)^n ≤ 2 := by
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp r) n).trans ?_
  rw [← exp_nat_mul]
  refine (exp_le_exp.mpr hn).trans ((exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans ?_)
  norm_num

theorem JetBound.second (h : JetBound f H B) (hS : S.Nonempty)
    (hL : 0 < L) (hc : 16*Fintype.card A*B^2 ≤ (L:ℝ)) (x : Ball I) :
    ((tilt L x).samples A).E (fun z => cnorm (part f S (point ∘ z))^2) ≤
      (2*H*B^S.card)^2 := by
  let r := 8/(L:ℝ)*B^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : (Sᶜ.card:ℝ)*r ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hr).trans ?_
    unfold r
    field_simp
    linarith only [hc]
  rw [smooth_sq f S x hL]
  calc
    _ ≤ ∑ T ∈ Sᶜ.powerset, r^T.card * (H * B^S.card)^2 := by
      refine sum_le_sum fun T hT => ?_
      have hd : Disjoint S T := disjoint_left.mpr fun i hi ht =>
        (mem_compl.mp (mem_powerset.mp hT ht)) hi
      have hw := h (S ∪ T) (hS.mono subset_union_left) x
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hw 2)
        (by positivity : 0 ≤ (8/(L:ℝ))^T.card)).trans (le_of_eq ?_)
      rw [card_union_of_disjoint hd,pow_add]
      unfold r
      rw [mul_pow (8/(L:ℝ)),pow_right_comm B 2]
      ring
    _ ≤ _ := by
      rw [← sum_mul,sum_powers]
      refine (mul_le_mul_of_nonneg_right (degree_sum hr hm) (sq_nonneg _)).trans ?_
      nlinarith only [sq_nonneg (H*B^S.card)]

theorem cost_sample (x : Ball I) (L : ℕ) (A : Type) [Fintype A] [DecidableEq A] :
    cost ((tilt L x).samples A) ((base I L).samples A) ≤ exp (↑(Fintype.card A*L : ℕ)) := by
  rw [cost_samples,Nat.cast_mul,exp_nat_mul]
  exact pow_le_pow_left₀ (cost_nn _ _) (cost_tilt x L) _

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Expand
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

open Transport

def principal (S Z : ℝ) (t r : ℕ) := Z * (S^1000)^r / S^(2*t)

def extra (t : ℕ) : ℝ := if t ≤ 1 then 11 else 0

def Initial {A I : Type} (f : (A → I) → ℂ) [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (p : ℕ) (S Z : ℝ) (y z : I → ℂ) : Prop :=
  ∀ T R : Finset A, Disjoint T R → T.card < p → R.card < p →
    ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
      ‖form f T R z w (word y)‖ ≤ principal S Z T.card R.card + extra T.card

def Remainder {A I : Type} (f : (A → I) → ℂ) [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (p : ℕ) (S Z : ℝ) (z : I → ℂ) : Prop :=
  ∀ T : Finset A, T.card = p →
    ∀ w : Words I Tᶜ → ℂ, cnorm w ≤ 1 →
      ‖form f T Tᶜ z w (fun _ => 1)‖ ≤ Z / S^(2*T.card)

def Expand : Prop :=
  ∀ {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p : ℕ} {S Z a b : ℝ} {f : (A → I) → ℂ} {x y z : I → ℂ},
    2 ≤ p → 1000 ≤ S → 1 ≤ Z → (Fintype.card A:ℝ) ≤ S →
    cnorm x ≤ 1 → cnorm y ≤ 1 → cnorm z ≤ 1 →
    0 ≤ a → 0 ≤ b → a^2+b^2 ≤ 1 → x = (a:ℂ) • y + (b:ℂ) • z →
    Initial f p S Z y z → Remainder f p S Z z →
    ∀ R : Finset A, R.card < p → ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
      ‖jet f R x ⬝ᵥ w‖ ≤ 10^4*√S*Z^2*(S^1000)^R.card

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Bounds
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I : Type} [Fintype I] {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

def accuracy (S : ℝ) (p : ℕ) := 1/S^(1000*p)

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma one : 1 ≤ S := by linarith only [g.base]
lemma pos : 0 < S := zero_lt_one.trans_le g.one
lemma z : 1 ≤ Z := by linarith only [g.levels,g.width]
lemma power {j : ℕ} (hj : j ≤ 2000*p) : S^j ≤ q :=
  (pow_le_pow_right₀ g.one hj).trans g.envelope
lemma size : S ≤ q := by simpa using g.power (by have := g.order; omega : 1 ≤ 2000*p)
lemma cap : S^p ≤ q := g.power (by omega)
lemma small : accuracy S p ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ g.one) |>.trans_eq (one_div_one)
lemma positive : 0 < accuracy S p := one_div_pos.mpr (pow_pos g.pos _)
lemma inverse : 1/q ≤ accuracy S p :=
  one_div_le_one_div_of_le (pow_pos g.pos _) (g.power (by omega))
lemma alphabet : (Fintype.card (Outcome (bandWidth D S)):ℝ) ≤ Z := by
  rw [Fintype.card_fin,Nat.cast_succ]
  exact (add_le_add (Nat.floor_le (by linarith only [g.width] :
    0 ≤ bandWidth D S / 8)) le_rfl).trans g.levels
lemma levels_le : (Fintype.card (Outcome (bandWidth D S)):ℝ) ≤ S := by
  rw [Fintype.card_fin,Nat.cast_succ]
  exact (add_le_add ((Nat.floor_le (by linarith only [g.width])).trans g.top) le_rfl).trans g.cost
lemma field (l : Outcome (bandWidth D S)) : exp (score l) ≤ S^p :=
  (le_log_iff_exp_le (pow_pos g.pos _)).mp ((score_bound g.width l).trans g.top)

lemma small_tail {P : ℝ} (hp : 0 < P) (hu : P ≤ q) :
    2 * exp (-k*((accuracy S p ^ 2 / 2) / P^2)^2) ≤ exp (-(q^80000)) := by
  have hq := g.room.pos
  have hk : 0 ≤ k := (pow_nonneg hq.le _).trans g.room.large
  have hn : 1/q^8 ≤ accuracy S p ^ 2 / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) g.inverse 2) (by norm_num))
    have ht : 2 ≤ q^6 := (by linarith only [g.room.size] : 2 ≤ q).trans
      (by simpa using g.room.mono (show 1 ≤ 6 by decide))
    field_simp
    exact ht
  have hh : 1 ≤ exp (q^100) := one_le_exp_iff.mpr (by positivity)
  refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) hh).trans g.room.gridCost)
  rw [neg_mul,neg_mul]
  gcongr 2 * exp (-(k * (?_ / ?_ ^ 2) ^ 2))

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Rates
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {I : Type} [Fintype I] {m n p A m₀ L Lr t r : ℕ} {S k q C D Z : ℝ}

def groupPrice (S : ℝ) (p m₀ A t : ℕ) :=
  2^t*(S^(20*t)/(m₀:ℝ)^(t^A) + t*(20*accuracy S p))+5*accuracy S p

lemma extra_nn (t : ℕ) : 0 ≤ extra t := by unfold extra; split <;> norm_num

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma pair_cost {j : ℕ} (hj : j ≤ 20*p) : S^p+S^j ≤ q := by
  have hn := g.order
  refine (add_le_add (pow_le_pow_right₀ g.one (by omega : p ≤ 20*p))
    (pow_le_pow_right₀ g.one hj)).trans ?_
  rw [← two_mul]
  refine le_trans ?_ (g.power (by omega : 20*p+1 ≤ 2000*p))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)

lemma weighted_cost (_ht : t ≤ p) (r : ℕ) : Z/S^(2*t) ≤ principal S Z t r := by
  unfold principal
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans g.z)
    (one_le_pow₀ (one_le_pow₀ g.one))) (pow_nonneg g.pos.le _)

lemma mesh_price (ht : t ≤ p) (r : ℕ) : 1/q ≤ principal S Z t r / 2 := by
  have hp := g.pos
  have hq := g.room.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (g.weighted_cost ht r) (by norm_num))
  rw [div_div,div_le_div_iff₀ hq (by positivity)]
  have h₀ : S^(2*t)*2 ≤ q := by
    refine le_trans ?_ (g.power (by have := g.order; omega : 2*t+1 ≤ 2000*p))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith only [g.base]) (by positivity)
  linarith only [h₀,le_mul_of_one_le_left hq.le g.z]

lemma interpolate_cost : S^p * (S * (1/q^16)) ≤ 1/q := by
  have hs := g.pos
  have hq := g.room.pos
  refine (mul_le_mul g.cap (mul_le_mul_of_nonneg_right g.size
    (by positivity : 0 ≤ 1/q^16)) (by positivity) hq.le).trans ?_
  field_simp
  exact one_le_pow₀ g.room.one

lemma main_cost (ht : 2 ≤ t) (hu : t ≤ p) :
    S^(20*t)/(m₀:ℝ)^(t^A) ≤ Z/S^(80*t) := by
  have h₀ := g.soft t ht hu
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have hm : 0 < (m₀:ℝ)^(t^A) := pos_of_mul_pos_right
    ((pow_pos hp _).trans_le h₀) hz.le
  rw [div_le_div_iff₀ hm (by positivity),← pow_add,
    show 20*t+80*t = 100*t by omega]
  exact h₀

lemma aux_cost (hu : t ≤ p) : S^2 * accuracy S p ≤ Z/S^(80*t) := by
  have hp := g.pos
  rw [accuracy,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add]
  exact (pow_le_pow_right₀ g.one (by have := g.order; omega :
    2+80*t ≤ 1000*p)).trans (le_mul_of_one_le_left (by positivity) g.z)

lemma group_cost (ht : 2 ≤ t) (hu : t ≤ p) (hs : (t:ℝ) ≤ S) :
    2*groupPrice S p m₀ A t ≤ Z/S^(2*t)/2 := by
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have hx := g.main_cost ht hu
  have hy := g.aux_cost hu
  have h₁ : (t:ℝ)*(20*accuracy S p) ≤ Z/S^(80*t) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [hs,g.base] : (t:ℝ)*20 ≤ S^2)
      g.positive.le).trans hy
  have h₂ : 5*accuracy S p ≤ Z/S^(80*t) :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [g.base] : (5:ℝ) ≤ S^2)
      g.positive.le).trans hy
  have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [g.base] : 2 ≤ S) t
  have hd := g.positive
  unfold groupPrice
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ht' (add_le_add hx h₁) (by positivity) (by positivity))
    (h₂.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=t) g.one)))) (by norm_num)).trans ?_
  have hv : 12*S^t*S^(2*t) ≤ S^(80*t) := by
    rw [mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_right (by linarith only [g.base] : 12 ≤ S)
      (by positivity)).trans ((pow_succ' _ _).symm.le.trans
        (pow_le_pow_right₀ g.one (by omega)))
  field_simp
  nlinarith only [hv]

lemma coarse_cost (hr : 1 ≤ r) (ht : t ≤ r) :
    2*(S^(10*(t+r))+5*accuracy S p) ≤ principal S Z t r / 2 := by
  have hp := g.pos
  let j := 10*(t+r)
  have hh : 5*accuracy S p ≤ 5*S^j :=
    mul_le_mul_of_nonneg_left (g.small.trans (one_le_pow₀ g.one)) (by norm_num)
  suffices he : 24*S^j*S^(2*t) ≤ Z*(S^1000)^r by
    rw [principal,div_div,le_div_iff₀ (by positivity)]
    change 2*(S^j+_) * _ ≤ _
    linarith only [he,mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le (2*t))]
  rw [mul_assoc,← pow_add,← pow_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) g.z)
  refine (mul_le_mul_of_nonneg_right (by linarith only [g.base] : 24 ≤ S)
    (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ g.one (by unfold j; omega)

lemma early_cost (ht : t ≤ 1) (r : ℕ) :
    2*5 ≤ principal S Z t r / 2 + extra t := by
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have h : 0 ≤ principal S Z t r := by unfold principal; positivity
  rw [extra,ite_eq_left ht]
  linarith only [h]

lemma exp_cost (ht : t ≤ p) (r : ℕ) :
    principal S Z t r / 2 + extra t + 1/q ≤
      principal S Z t r + extra t := by
  linarith only [g.mesh_price ht r]

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.SplitBall
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {I : Type} [Fintype I] [DecidableEq I] {P R : Mat I}

def InSpace (P : Mat I) (y : I → ℂ) := cnorm y ≤ 1 ∧ opC P y = y

omit [DecidableEq I] in
lemma radial_in (hp : P*P = P) (x : I → ℂ) :
    ∃ y, InSpace P y ∧ (cnorm (opC P x):ℂ) • y = opC P x := by
  let v := opC P x
  let y := (cnorm v : ℂ)⁻¹ • v
  have hv : opC P v = v := by unfold v; rw [← opC_mul,hp]
  have hy : opC P y = y := by unfold y; rw [opC_smul,hv]
  have hw := dual_le (star v)
  rw [unitDual,cnorm_star,star_star] at hw
  refine ⟨y,⟨hw,hy⟩,?_⟩
  change (cnorm v:ℂ) • ((cnorm v:ℂ)⁻¹ • v) = v
  rcases (cnorm_nn v).eq_or_lt with h|h
  · rw [cnorm_eq_zero.mp h.symm]
    simp
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') v

lemma parts_perp (hs : Pᵀ = P) (hp : P*P = P) (x : I → ℂ) :
    opC P x ⬝ᵥ star (opC (1-P) x) = 0 := by
  rw [← opC_star,opC_dot,hs,← opC_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  simp [opC]

lemma parts_whole (P : Mat I) (x : I → ℂ) : opC P x + opC (1-P) x = x := by
  have he : (1-P).map Complex.ofReal = (1:Matrix I I ℂ) - P.map Complex.ofReal := by
    ext i j
    simp [Matrix.one_apply,apply_ite]
  rw [opC,opC,he,sub_mulVec,one_mulVec,add_sub_cancel]

theorem split_ball (hs : Pᵀ = P) (hp : P*P = P) {x : I → ℂ} (hx : cnorm x ≤ 1) :
    ∃ (a b : ℝ) (y z : I → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ 1 ∧
      InSpace P y ∧ InSpace (1-P) z ∧ x = (a:ℂ) • y + (b:ℂ) • z := by
  have hh : (1-P)*(1-P) = 1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  obtain ⟨y,hy,he⟩ := radial_in hp x
  obtain ⟨z,hz,he'⟩ := radial_in hh x
  refine ⟨cnorm (opC P x),cnorm (opC (1-P) x),y,z,cnorm_nn _,cnorm_nn _,?_,hy,hz,?_⟩
  · have hm := cnorm_add_sq (opC P x) (opC (1-P) x)
    rw [parts_whole,parts_perp hs hp,Complex.zero_re,mul_zero,add_zero] at hm
    rw [← hm]
    exact pow_le_one₀ (cnorm_nn _) hx
  rw [he,he',parts_whole]

variable {U : Type} [Fintype U] {k q : ℝ}

lemma Room.cgrid (g : Room k q) (hu : (Fintype.card (RealSpace U):ℝ) ≤ q^25) :
    ∃ (J : Type) (_ : Fintype J) (w : J → U → ℂ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ j, cnorm (w j) ≤ 1) ∧
      ∀ v, cnorm v ≤ 1 → ∃ j, cnorm (v-w j) ≤ 1/q^16 := by
  obtain ⟨J,fJ,w,hJ,hw,he⟩ := g.grid hu (fun x => vnorm x ≤ 1) (fun _ h => h)
  refine ⟨J,fJ,fun j => decode U *ᵥ lift (w j),hJ,?_,?_⟩
  · intro j
    rw [← encode_norm,encode_decode]
    exact hw j
  intro v hv
  obtain ⟨j,hj⟩ := he (encode v) (by rwa [encode_norm])
  refine ⟨j,?_⟩
  rw [cnorm_sub_comm,← encode_norm,encode_sub,encode_decode]
  exact hj

omit [DecidableEq I] in
lemma Room.narrow (g : Room k q) {B : Matrix I U ℝ}
    (hu : (Fintype.card (RealSpace U):ℝ) ≤ q^25) (hb : Op B 1) (he : P = B*Bᵀ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → I → ℂ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ j, cnorm (w j) ≤ 1) ∧
      ∀ v, InSpace P v → ∃ j, cnorm (v-w j) ≤ 1/q^16 := by
  obtain ⟨J,fJ,w,hJ,hw,hh⟩ := g.cgrid hu
  refine ⟨J,fJ,fun j => opC B (w j),hJ,?_,?_⟩
  · exact fun j => (small_c hb.small _).trans (hw j)
  intro v hv
  obtain ⟨j,hj⟩ := hh (opC Bᵀ v) ((small_c hb.transpose.small _).trans hv.1)
  refine ⟨j,?_⟩
  have h := (small_c hb.small _).trans hj
  rw [opC,mulVec_sub] at h
  change cnorm (opC B (opC Bᵀ v) - opC B (w j)) ≤ _ at h
  rwa [← opC_mul,← he,hv.2] at h

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.SplitNet
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {q k δ : ℝ}

def margins (u : Signal μ I) (F : Matrix (A → I) I ℝ) :=
  ∑ i, front u (face F i)

omit [DecidableEq I] in
lemma margins_psd (u : Signal μ I) (F : Matrix (A → I) I ℝ) :
    (margins u F).PosSemidef :=
  posSemidef_sum _ fun i _ => front_psd u (face F i)

omit [DecidableEq I] in
lemma margins_trace (hq : 0 < q) (ha : (Fintype.card A:ℝ) ≤ q) (h : Op F q) :
    (margins u F).trace ≤ q^3 := by
  rw [margins,trace_sum]
  refine (sum_le_sum (fun i _ => front_bound (a:=u) (axis_op h i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pow_succ' q 2]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

omit [DecidableEq I] in
lemma margins_dom (i : A) : Dom (front u (face F i)) (margins u F) := by
  intro z
  rw [margins,quad_sum]
  exact single_le_sum (f:=fun i => quad (front u (face F i)) z)
    (fun _ _ => quad_nonneg (front_psd _ _) _) (mem_univ i)

lemma high_dom {H : Mat I} (h : High H (1/q^20)) (g : Room k q)
    (hd : 1/q ≤ δ) {v : I → ℝ} (hv : vnorm v ≤ 1) (he : (1-h.Q) *ᵥ v = v) :
    quad H v ≤ δ^2 := by
  have hs : (1-h.Q)ᵀ = 1-h.Q := by rw [transpose_sub,transpose_one,h.symm]
  have hh := quad_compress (1-h.Q) H v
  rw [hs,he] at hh
  have hu := h.upper v
  rw [hh,quad_smul,quad_one,← vnorm_sq] at hu
  have hq := g.pos
  refine hu.trans ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (vnorm_nn _) hv)).trans ?_)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))

lemma high_low (h : High (margins u F) (1/q^20)) (g : Room k q)
    (hd : 1/q ≤ δ) {z : I → ℂ} (hz : InSpace (1-h.Q) z) : Diffuse u F δ z := by
  refine ⟨hz.1,fun j b => (margins_dom j _).trans
    (high_dom h g hd ((axisPart_norm _ b).trans hz.1) ?_)⟩
  cases b
  · change (1-h.Q) *ᵥ imVec z = _
    rw [← opC_im,hz.2]
    rfl
  change (1-h.Q) *ᵥ reVec z = _
  rw [← opC_re,hz.2]
  rfl

structure SplitNet (u : Signal μ I) (F : Matrix (A → I) I ℝ) (q δ : ℝ) where
  J : Type
  [fin : Fintype J]
  w : J → I → ℂ
  size : (Fintype.card J:ℝ) ≤ exp (q^100)
  unit : ∀ j, cnorm (w j) ≤ 1
  split : ∀ x : I → ℂ, cnorm x ≤ 1 →
    ∃ (a b : ℝ) (y z : I → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ 1 ∧
      cnorm y ≤ 1 ∧ Diffuse u F δ z ∧ x = (a:ℂ) • y + (b:ℂ) • z ∧
      ∃ j, cnorm (y-w j) ≤ 1/q^16

instance {μ : Law X} {u : Signal μ I} {F : Matrix (A → I) I ℝ} {q δ : ℝ} (obj : SplitNet u F q δ) : Fintype obj.J := obj.fin

def splitNet (u : Signal μ I) (g : Room k q) (hd : 1/q ≤ δ)
    (ha : (Fintype.card A:ℝ) ≤ q) (h : Op F q) : SplitNet u F q δ := by
  have hp := g.pos
  let H := High.make (margins_psd u F) (by positivity : 0 ≤ 1/q^20)
  apply Classical.choice
  obtain ⟨U,fU,B,hB,hQ,hU⟩ := H.budget
  have hh := hU.trans (margins_trace hp ha h)
  rw [one_div,inv_mul_le_iff₀ (by positivity),← pow_add] at hh
  change (Fintype.card U:ℝ) ≤ q^23 at hh
  have h₂ : (Fintype.card (RealSpace U):ℝ) ≤ q^25 := by
    rw [Fintype.card_sum,Nat.cast_add]
    exact (le_trans (by linarith only [hh,Nat.cast_nonneg (α:=ℝ) (Fintype.card U)] :
      (Fintype.card U:ℝ)+Fintype.card U ≤ 100*q^23) (g.next 23)).trans (g.mono (by decide))
  obtain ⟨J,fJ,w,hJ,hw,he⟩ := g.narrow h₂ hB hQ
  refine ⟨⟨J,w,hJ,hw,fun x hx => ?_⟩⟩
  obtain ⟨a,b,y,z,ha,hb,hc,hy,hz,hx⟩ := split_ball H.symm H.square hx
  exact ⟨a,b,y,z,ha,hb,hc,hy.1,high_low H g hd hz,hx,he y hy⟩

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Trial
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

structure Trial (u : Signal μ I) (F : Matrix (A → I) I ℝ) (m n p E m₀ : ℕ)
    (S k q C D Z : ℝ) (L Lr : ℕ) : Prop where
  g : Budget I m n p E m₀ S k q C D Z L Lr
  count : (Fintype.card A:ℝ) ≤ S
  absent : NoProduct u q p (Fintype.card A) m₀ E
  iso : u.ensemble.Isotropic 2
  regular : Scalar μ k 1 u.v
  ready : Ready F S p

def SlotTests (u : Signal μ I) (F : Matrix (A → I) I ℝ) (T R : Finset A)
    (δ r : ℝ) (y : Words I (T∪R)ᶜ → ℂ) (x : X) : Prop :=
  ∀ z : I → ℂ, Diffuse u F δ z → ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
    ‖form (lift (F *ᵥ u.v x)) T R z w y‖ ≤ r

omit [DecidableEq I] in
lemma SlotTests.mono {r r' δ : ℝ} {x : X} {y : Words I (T∪R)ᶜ → ℂ}
    (h : SlotTests u F T R δ r y x) (he : r ≤ r') : SlotTests u F T R δ r' y x :=
  fun z hz w hw => (h z hz w hw).trans he

omit [DecidableEq I] in
lemma tests_pair {r δ : ℝ} {j : ℕ} {y : Words I (T∪R)ᶜ → ℂ}
    (g : Room k q)
    (h : ∀ b, Usual μ q (j+1) (SlotTests u F T R δ r (lift (axisPart y b)))) :
    Usual μ q j (SlotTests u F T R δ (2*r) y) := by
  refine ((h true).and (h false) g).mono fun x _ hx z hz w hw => ?_
  exact form_parts fun b => by cases b; exact hx.2 z hz w hw; exact hx.1 z hz w hw

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

lemma length (T : Finset A) : (T.card:ℝ) ≤ S :=
  (Nat.cast_le.mpr (card_le_univ T)).trans h.count

lemma rough {x : X} (hx : 0 < μ x) : cnorm (lift (F *ᵥ u.v x)) ≤ S^p := by
  rw [cnorm_lift]
  simpa only [mul_one] using h.ready.1.eval (unit u x hx)

lemma extract_close (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    (u₀ : I) (i₀ : Fin T.card) {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    let B := extract F (T∪R) (gather (T:=T) u₀ i₀ R) y
    ∃ G, Op G (S^(20*T.card)) ∧ hs2 (B-G) ≤ 12*Fintype.card I*(accuracy S p)^2 := by
  intro B
  have hg := gather_inj (T:=T) u₀ i₀ R
  rcases hr with hr|hr
  · have he := card_le_card (subset_union_left (s₁:=T) (s₂:=R))
    have he' := card_union_le T R
    have h₀ := (h.ready.2 (T∪R) (by omega) (by omega)).1
    obtain ⟨G,hG,hh⟩ := extract_approx h₀ hg hy
    exact ⟨G,hG.mono (pow_le_pow_right₀ h.g.one (by omega)),hh⟩
  refine ⟨B,(extract_op h.ready.1 hg hy).mono (pow_le_pow_right₀ h.g.one (by omega)),?_⟩
  rw [sub_self,hs2_tr,Matrix.mul_zero,trace_zero]
  positivity

theorem grouped_axis (hd : Disjoint T R) (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 19998
      (SlotTests u F T R (accuracy S p) (groupPrice S p m₀ E T.card) (lift y)) := by
  have hi : 0 < Fintype.card I :=
    PowersEntropy.State.rank_pos u.ensemble.state |>.trans_le (rank_le_card_height _)
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hi
  let i₀ : Fin T.card := ⟨0,by omega⟩
  have hf := extract_op h.ready.1 (gather_inj (T:=T) u₀ i₀ R) hy
  obtain ⟨G,hG,herr⟩ := h.extract_close ht hp hr u₀ i₀ hy
  have hm := NoProduct.close h.g.room h.absent h.regular h.iso ht hp
    ((h.length T).trans h.g.size) (W:=fun _ => I × Words I R)
    (fun _ => gather_card hd (by omega) hi)
    hf hG (one_le_pow₀ h.g.one) herr (h.g.pair_cost (by omega)) h.g.inverse
  exact hm.mono fun _ _ hx z hz w hw => form_group hd hx hy hz hw

theorem grouped (hd : Disjoint T R) (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    {y : Words I (T∪R)ᶜ → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19997
      (SlotTests u F T R (accuracy S p) (Z/S^(2*T.card)/2) y) := by
  have hm := tests_pair (j:=19997) h.g.room (fun b =>
    h.grouped_axis hd ht hp hr ((axisPart_norm y b).trans hy))
  exact hm.mono fun _ _ hx => hx.mono (h.g.group_cost ht hp (h.length T))

end Trial
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Fixed
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

lemma trivial_axis (ht : T.card ≤ 1) (hr : R.card = 0)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 80000 (SlotTests u F T R (accuracy S p) 5 (lift y)) := by
  let s := T ∪ R
  let M := contractY (Words I s) y * cutMatrix F s
  have hm : Op M q := ((contract_op _ hy).on_left (cutMatrix_op h.ready.1 _)).mono h.g.cap
  suffices hh : Usual μ q 80000 (fun x => vnorm (M *ᵥ u.v x) ≤ 5) from
    hh.mono fun x _ hx z hz w hw => (form_coarse hz.1 hw F (u.v x) y).trans hx
  have he : s.card ≤ 1 := (card_union_le T R).trans (by omega)
  by_cases hs : s.card = 0
  · have hd : Fintype.card (Words I s) = 1 := by rw [word_card,hs,pow_zero]
    exact (image_constant h.g.room h.regular h.iso hm h.g.dimension hd h.g.inverse).mono
      (fun _ _ hx => hx.trans (by linarith only [h.g.small]))
  have hb := (h.ready.2 s (by omega) (by have := h.g.order; omega)).2 (by omega)
  exact image_linear h.g.room h.regular h.iso hm (hb y hy)

lemma free_axis (ht : T.card ≤ R.card) (hp : R.card < p) (hr : 1 ≤ R.card)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 80000 (SlotTests u F T R (accuracy S p)
      (S^(10*(T.card+R.card))+5*accuracy S p) (lift y)) := by
  let s := T ∪ R
  let M := contractY (Words I s) y * cutMatrix F s
  have hm : Op M (S^p) := (contract_op _ hy).on_left (cutMatrix_op h.ready.1 _)
  have hs : 1 ≤ s.card := hr.trans (card_le_card subset_union_right)
  have he : s.card ≤ T.card+R.card := card_union_le _ _
  have hb := (h.ready.2 s hs (by omega)).1
  obtain ⟨G,hg,h₁⟩ := hb y hy
  have hv := error_usual h.g.room h.regular ((hm.sub hg).mono (h.g.pair_cost (by omega)))
    h.g.inverse (image_mean h.iso h₁)
  refine hv.mono fun x hx hu z hz w hw => ?_
  refine (form_coarse hz.1 hw F (u.v x) y).trans ?_
  have h₀ := hg.apply (u.v x)
  rw [norm_unit _ _ hx,mul_one] at h₀
  have h₂ := ScaleModel.vnorm_add (G *ᵥ u.v x) ((M-G) *ᵥ u.v x)
  rw [← Matrix.add_mulVec,add_sub_cancel] at h₂
  exact h₂.trans (add_le_add (h₀.trans (pow_le_pow_right₀ h.g.one (by omega))) hu)

theorem fixed (hd : Disjoint T R) (ht : T.card < p) (hr : R.card < p)
    {y : Words I (T∪R)ᶜ → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19997 (SlotTests u F T R (accuracy S p)
      (principal S Z T.card R.card / 2 + extra T.card) y) := by
  by_cases hg : 2 ≤ T.card ∧ R.card ≤ T.card
  · refine (h.grouped hd hg.1 ht.le (Or.inl hg.2) hy).mono fun _ _ hx => hx.mono ?_
    exact (div_le_div_of_nonneg_right (h.g.weighted_cost ht.le R.card)
      (by norm_num)).trans (le_add_of_nonneg_right (extra_nn _))
  by_cases hz : R.card = 0
  · have h₀ := tests_pair (j:=79999) h.g.room (fun b =>
      h.trivial_axis (T:=T) (by omega) hz ((axisPart_norm y b).trans hy))
    exact (h₀.weaken h.g.room (by decide)).mono fun _ _ hx =>
      hx.mono (h.g.early_cost (by omega) _)
  have h₀ := tests_pair (j:=79999) h.g.room (fun b =>
    h.free_axis (T:=T) (by omega) hr (by omega) ((axisPart_norm y b).trans hy))
  exact (h₀.weaken h.g.room (by decide)).mono fun _ _ hx =>
    hx.mono ((h.g.coarse_cost (by omega) (by omega)).trans (le_add_of_nonneg_right (extra_nn _)))

end Trial
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Few
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {r : ℕ}

def few (A : Type) [Fintype A] [DecidableEq A] (p : ℕ) :=
  univ.filter fun T : Finset A => T.card ≤ p

lemma few_count (ha : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ((few A p).card:ℝ) ≤ 2*S^(2*p) := by
  have h : 0 < S := by linarith
  have ht : (Fintype.card A:ℝ)*(1/S^2) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← div_le_iff₀ (by positivity),← mul_one_div,← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ T ∈ few A p, (1/S^2)^T.card) (sum_le_sum ?_) ?_
  · intro T hT
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (mem_filter.mp hT).2))
  refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => by positivity)) ?_
  rw [← powerset_univ,Transport.sum_powers,card_univ]
  exact Transport.degree_sum (by positivity) ht

omit [DecidableEq I] in
lemma Budget.usual (g : Budget I m n p E m₀ S k q C D Z L Lr)
    (ha : (Fintype.card A:ℝ) ≤ S)
    (hr : 100 ≤ r) {P : Finset A → X → Prop}
    (h : ∀ s : Finset A, s.card ≤ p → Usual μ q (r+1) (P s)) :
    Usual μ q r (fun x => ∀ s : Finset A, s.card ≤ p → P s x) := by
  have ht : ((few A p).card:ℝ) ≤ exp (q^100) := by
    refine (few_count ha g.base).trans (le_trans ?_ g.room.short)
    refine le_trans ?_ (g.power (by have := g.order; omega : 2*p+1 ≤ 2000*p))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)
  refine (Usual.all (F:=P) g.room hr ht (fun s hs => h s (mem_filter.mp hs).2)).mono ?_
  exact fun _ _ hx s hs => hx s (mem_filter.mpr ⟨mem_univ _,hs⟩)

open Transport

def GridGood (u : Signal μ I) (F : Matrix (A → I) I ℝ)
    (p : ℕ) (S Z : ℝ) (y : I → ℂ) (x : X) : Prop :=
  ∀ T R : Finset A, Disjoint T R → T.card < p → R.card < p →
    SlotTests u F T R (accuracy S p) (principal S Z T.card R.card / 2 + extra T.card)
      (word y) x

omit [DecidableEq I] in
lemma word_unit {y : I → ℂ} (hy : cnorm y ≤ 1) :
    cnorm (word y : (A → I) → ℂ) ≤ 1 := cprod_one (v:=fun _ : A => y) (V:=fun _ => I)
      (fun _ => hy)

lemma empty_one (I : Type) [Fintype I] [DecidableEq I] (T : Finset A) :
    cnorm (fun _ : Words I (T∪Tᶜ)ᶜ => (1:ℂ)) ≤ 1 := by
  rw [cnorm_iff zero_le_one]
  simp

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

theorem at_point {y : I → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19995 (GridGood u F p S Z y) := by
  let P := fun (T R : Finset A) (x : X) => Disjoint T R → T.card < p → R.card < p →
    SlotTests u F T R (accuracy S p) (principal S Z T.card R.card / 2 + extra T.card)
      (word y) x
  have he (T R : Finset A) : Usual μ q 19997 (P T R) := by
    by_cases hd : Disjoint T R ∧ T.card < p ∧ R.card < p
    · exact (h.fixed hd.1 hd.2.1 hd.2.2 (word_unit hy)).mono fun _ _ hx _ _ _ => hx
    exact Usual.everywhere fun _ _ h₁ h₂ h₃ => (hd ⟨h₁,h₂,h₃⟩).elim
  have h₁ (T : Finset A) := h.g.usual h.count (by decide : 100 ≤ 19996)
    (P:=P T) (fun R _ => he T R)
  have h₂ := h.g.usual h.count (by decide : 100 ≤ 19995)
    (P:=fun T x => ∀ R : Finset A, R.card ≤ p → P T R x)
    (fun T _ => h₁ T)
  exact h₂.mono fun x _ hx T R hd ht hr => hx T ht.le R hr.le hd ht hr

theorem remainder :
    Usual μ q 19996 (fun x => ∀ z, Diffuse u F (accuracy S p) z →
      Remainder (lift (F *ᵥ u.v x)) p S Z z) := by
  let P := fun (T : Finset A) x => T.card = p →
    SlotTests u F T Tᶜ (accuracy S p) (Z/S^(2*T.card)) (fun _ => 1) x
  have he (T : Finset A) : Usual μ q 19997 (P T) := by
    by_cases ht : T.card = p
    · have h₀ := h.grouped (disjoint_compl_right (a:=T)) (by rw [ht]; exact h.g.order)
        ht.le (Or.inr ht) (empty_one I T)
      have hs := h.g.pos
      have hz := zero_lt_one.trans_le h.g.z
      exact h₀.mono fun _ _ hx _ => hx.mono (half_le_self (by positivity))
    exact Usual.everywhere fun _ _ h' => (ht h').elim
  have hm := h.g.usual h.count (by decide : 100 ≤ 19996) (P:=P) (fun T _ => he T)
  exact hm.mono fun _ _ hx z hz T ht w hw => hx T ht.le ht z hz w hw

end Trial
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Interpolation
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer CubePower
open ScaleModel hiding word jet
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

open Transport

omit [DecidableEq I] in
lemma word_gap {y y' : I → ℂ} (hy : cnorm y ≤ 1) (hy' : cnorm y' ≤ 1)
    (hd : cnorm (y-y') ≤ 1/q^16) :
    cnorm ((word y : (A → I) → ℂ) - word y') ≤ (Fintype.card A:ℝ)*(1/q^16) := by
  have he := (product_gap (I:=A) (T:=fun _ => I) (v:=fun _ => y) (w:=fun _ => y')
      (fun _ => hy) (fun _ => hy') (fun _ => hd) le_rfl)
  rw [one_pow,one_mul] at he
  exact he

lemma jet_form (f : (A → I) → ℂ) (R : Finset A) (v : I → ℂ) (w : Words I R → ℂ) :
    jet f R v ⬝ᵥ w = form f ∅ R v w (word v) := by
  rw [jet,part_test,form,dotProduct]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_empty,one_mul,word,Transport.trim]
  rw [prod_coe_sort (∅∪R)ᶜ (fun i => v (a i)),empty_union]
  ring

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

set_option maxHeartbeats 600000 in
lemma interpolate {x : X} (hx : 0 < μ x)
    {y y' z : I → ℂ} (hy : cnorm y ≤ 1) (hy' : cnorm y' ≤ 1)
    (hd : cnorm (y-y') ≤ 1/q^16) (hz : Diffuse u F (accuracy S p) z)
    (he : GridGood u F p S Z y' x) :
    Initial (lift (F *ᵥ u.v x)) p S Z y z := by
  intro T R hd' ht hr w hw
  refine (form_lip (T:=T) hz.1 hw (lift (F *ᵥ u.v x)) (word y) (word y')).trans ?_
  refine le_trans (add_le_add (he T R hd' ht hr z hz w hw) ?_) (h.g.exp_cost ht.le _)
  refine le_trans ?_ h.g.interpolate_cost
  have hs := h.g.pos
  have hq := h.g.room.pos
  refine mul_le_mul (h.rough hx) ?_ (cnorm_nn _) (by positivity)
  have hm : (Fintype.card (↥(T∪R)ᶜ):ℝ) ≤ S := by
    rw [Fintype.card_coe]
    exact h.length _
  exact (word_gap hy hy' hd).trans (mul_le_mul_of_nonneg_right hm (by positivity))

lemma large_jet {x : X} (hx : 0 < μ x) (R : Finset A) (hr : p ≤ R.card)
    (v : I → ℂ) (hv : cnorm v ≤ 1) (w : Words I R → ℂ) (hw : cnorm w ≤ 1) :
    ‖jet (lift (F *ᵥ u.v x)) R v ⬝ᵥ w‖ ≤ 10^4*√S*Z^2*(S^1000)^R.card := by
  rw [jet_form]
  refine (form_norm (T:=∅) hv hw (lift (F *ᵥ u.v x)) (word v)).trans ?_
  refine (mul_le_of_le_one_right (cnorm_nn _) (word_unit hv)).trans ?_
  refine (h.rough hx).trans ?_
  rw [← pow_mul]
  have he : 1 ≤ 10^4*√S*Z^2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_sqrt.mpr h.g.one))
      (one_le_pow₀ h.g.z)
  exact (pow_le_pow_right₀ h.g.one (by omega : p ≤ 1000*R.card)).trans
    (le_mul_of_one_le_left (pow_nonneg h.g.pos.le _) he)

end Trial
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Short
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

abbrev Short (A : Type) (p : ℕ) := {s : Finset A // 1 ≤ s.card ∧ s.card ≤ 2*p}
abbrev Band (U : ℝ) := {l : Outcome U // l ≠ 0}

variable {A : Type} [Fintype A] [DecidableEq A] {p : ℕ} {S : ℝ}

lemma cuts_sum (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ∑ s : Short A p, (1/S^2)^s.val.card ≤ 2 := by
  have hp : 0 < S := by linarith
  have hm : (Fintype.card A:ℝ)*(1/S^2) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc
    _ ≤ ∑ s : Finset A, (1/S^2)^s.card := by
      let v := fun s : Short A p => s.val
      have hh := sum_le_univ_sum_of_nonneg (s:=univ.image v)
        (f:=fun s : Finset A => (1/S^2)^s.card) (fun _ => by positivity)
      rwa [sum_image (Subtype.val_injective.injOn)] at hh
    _ ≤ 2 := by
      rw [← powerset_univ,Transport.sum_powers,card_univ]
      exact Transport.degree_sum (by positivity) hm

lemma weighted_cuts (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ∑ s : Short A p, (S^(10*s.val.card))⁻¹ * S^(4*s.val.card) ≤ 2/S^4 := by
  have hp : 0 < S := by linarith
  rw [le_div_iff₀' (by positivity),mul_sum]
  refine le_trans ?_ (cuts_sum h hs (p:=p))
  refine sum_le_sum fun s _ => ?_
  rw [div_pow,one_pow,← pow_mul]
  have he : S^4*S^(4*s.val.card)*S^(2*s.val.card) ≤ S^(10*s.val.card) := by
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by have := s.property.1; omega)
  field_simp
  exact he

lemma short_count (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    (Fintype.card (Short A p):ℝ) ≤ 2*S^(4*p) := by
  have hp : 0 < S := by linarith
  rw [← div_le_iff₀ (by positivity),← mul_one_div]
  refine le_trans ?_ (cuts_sum h hs (p:=p))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun s _ => ?_
  rw [div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by have := s.property.2; omega))

variable {I : Type} [Fintype I] {m n R m₀ L Lr : ℕ} {k q C D Z : ℝ}

abbrev Tag (U : ℝ) (A : Type) (p : ℕ) := Band U × Short A p

namespace Budget
variable (g : Budget I m n p R m₀ S k q C D Z L Lr)
include g

lemma band : (Fintype.card (Band (bandWidth D S)):ℝ) ≤ S :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)).trans g.levels_le

lemma short_le (h : (Fintype.card A:ℝ) ≤ S) :
    (Fintype.card (Short A p):ℝ) ≤ q := by
  refine (short_count h g.base).trans (le_trans ?_ (g.power
    (j:=4*p+1) (by have := g.order; omega)))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)

lemma tags_le (h : (Fintype.card A:ℝ) ≤ S) :
    (Fintype.card (Tag (bandWidth D S) A p):ℝ) ≤ exp (q^100) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact (mul_le_mul (g.band.trans g.size) (g.short_le h) (by positivity) g.room.pos.le).trans
    ((sq q).symm.le.trans (g.room.short_power (by decide)))

lemma tags_cost (h : (Fintype.card A:ℝ) ≤ S)
    {H : Tag (bandWidth D S) A p → Mat I}
    (hh : ∀ t, (H t).trace ≤ Fintype.card I * S^(4*t.2.val.card)) :
    2*log (S^p)*(∑ t, (S^(10*t.2.val.card))⁻¹ * (H t).trace) ≤ Fintype.card I := by
  have hp := g.pos
  have hc := log_nonneg (one_le_pow₀ (n:=p) g.one)
  refine le_trans (b:=2*log (S^p)*((Fintype.card (Band (bandWidth D S)):ℝ) *
    (Fintype.card I * (2/S^4)))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fintype.sum_prod_type,← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun l _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_cuts (p:=p) h g.base)
      (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    exact (mul_le_mul_of_nonneg_left (hh (l,s)) (by positivity : 0 ≤
      (S^(10*s.val.card))⁻¹)).trans_eq (mul_left_comm _ _ _)
  · refine le_trans (b:=2*S*(S*(Fintype.card I*(2/S^4)))) ?_ ?_
    · gcongr
      · linarith only [g.cost]
      exact g.band
    field_simp
    have hh : 4 ≤ S^2 := by nlinarith only [g.base]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.OneCut
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second
open ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {l : Outcome (bandWidth D S)} {s : Finset (Option (Fin m))}

lemma pair_tail (h : Room k q) {a : ℝ} (ha : a ≤ exp (-(q^80000))) :
    a + exp (-(k^(1/8:ℝ))) ≤ exp (-(q^11999)) := by
  exact (add_le_add (ha.trans (exp_le_exp.mpr (neg_le_neg
    (h.mono (by decide : 12000 ≤ 80000))))) (h.tiny le_rfl)).trans (h.pair _)

set_option maxHeartbeats 800000 in
theorem one_cut (g : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v)
    (hl : l ≠ 0) (hs : 1 ≤ s.card) (ht : s.card ≤ 2*p) :
    ∃ H : Mat I, H.PosSemidef ∧ H.trace ≤ Fintype.card I * S^(4*s.card) ∧
      ∀ M : Mat I, Op M 1 → Dom (Mᵀ*H*M) (S^(10*s.card) • (1:Mat I)) →
        Usual μ q 11997 (fun x => Fits (component u m l x M) S p s) := by
  obtain ⟨b,c,t,r,N,E,V,R,ε,U,w,h₁,h₂,h₃,hb,hc',ht',h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ :=
    g.cuts s.card hs ht (Words I s) (word_card _)
  let T := program u s l
  let a := u.copies m
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  have hT : Op T (S^p) := program_op u s (g.field l)
  have hr : RowCap T r := program_row u (g.field l) h₅
  have hco : Coarse a T b (accuracy S p) := coarse h₁ hm hc hu (g.field l) h₂ h₃
  obtain ⟨J,hJ,hw⟩ := cut h₆ hb hc' h₄ hreg ha hT hr hco
  let B := restore d (project J T)
  have hop' : Op B U := hJ.restore hT ht' hd.le h₁₁.scale.le h₁₀
  have hh : (baseline a B).trace ≤ d*S^(4*s.card) := by
    rw [show B = restore d (project J T) from rfl,restore_cost _ hd.le]
    exact mul_le_mul_of_nonneg_left ((program_energy hu hl hJ h₈ hop hc).trans h₉) hd.le
  refine ⟨baseline a B,baseline_psd _ _,hh,fun M hM hH => ?_⟩
  have hp : Usual μ q 11999 (fun x => Op (block T (a.v x) -
      block (project J T) (a.v x)) (2*accuracy S p)) :=
    hw.trans (pair_tail g.room (g.small_tail (pow_pos g.pos _) g.cap))
  have hg : Usual μ q 11999 (fun x =>
      hs2 (gram B (a.v x) - baseline a B) ≤ d*(accuracy S p)^4) := by
    simp only [Usual,not_le]
    exact (gram_error h₁₁ ha hop' hd).trans ((g.room.tiny (by norm_num :
      (1/8:ℝ) ≤ 1/2)).trans (exp_le_exp.mpr (neg_le_neg (g.room.mono (by decide)))))
  have hf : Usual μ q 11999 (fun x => s.card = 1 → Op (block T (a.v x)) 3) := by
    by_cases he : s.card = 1
    · refine Usual.mono (P:=fun x => Op (block T (a.v x)) 3) ?_ (fun _ _ h _ => h)
      exact (first_limit h₆ g.room hreg hc' g.cap (h₇ he) g.small ha hT hr
        (program_flat hu hl he)).trans (pair_tail g.room le_rfl)
    exact Usual.everywhere fun _ _ h => (he h).elim
  refine ((hp.and hg g.room).and (hf.weaken g.room (by decide)) g.room).mono ?_
  intro x _ hx
  rw [Fits,component_cutMatrix]
  have he : 2 ≤ S^(10*s.card) := (by linarith only [g.base] : 2 ≤ S).trans
    (le_self_pow₀ g.one (by omega))
  refine ⟨approximate hx.1.1 hx.1.2 hM hH (by linarith) (by linarith) ?_,
    fun h => linear_bound (hx.2 h) hM⟩
  nlinarith only [mul_le_mul_of_nonneg_right he (by linarith only [he] : 0 ≤ S^(10*s.card))]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Preparation
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second
open ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {l : Outcome (bandWidth D S)} {s : Finset (Option (Fin m))}

private lemma chooseGate {B V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
    (g : Budget I m n p A m₀ S k q C D Z L Lr)
    (hu : u.ensemble.Isotropic 2) (a : Signal μ V)
    (ht : (Fintype.card B : ℝ) ≤ S)
    (H : Tag (bandWidth D S) B p → Mat I)
    (hH : ∀ t, (H t).PosSemidef)
    (htr : ∀ t, (H t).trace ≤ Fintype.card I * S^(4*t.2.val.card)) :
    ∃ G : Measurement Bool I, (∀ i, Op (G.F i) 1) ∧
      -1 ≤ ((extend V G).law (u.prod a).ensemble.state).E (penalty (log (S^p))) ∧
      ∀ t, Dom ((G.F false)ᵀ * H t * G.F false) (S^(10*t.2.val.card) • (1:Mat I)) :=
  by
    have hs := g.tags_cost ht htr
    let R := fun t : Tag (bandWidth D S) B p => S^(10*t.2.val.card)
    have hr : ∀ t, 0 < R t := by intro t; unfold R; exact pow_pos g.pos _
    refine simultaneous hu a (log_nonneg (one_le_pow₀ (n:=p) g.one)) hH hr ?_
    exact hs

theorem prepare (g : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v) :
    ∃ G : Measurement Bool I, (∀ i, Op (G.F i) 1) ∧
      -1 ≤ ((extend (Fin m → I) G).law (u.prod (u.copies m)).ensemble.state).E
        (penalty (log (S^p))) ∧
      Usual μ q 11996 (fun x => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
        Ready (component u m l x (G.F false)) S p) := by
  let T := Tag (bandWidth D S) (Option (Fin m)) p
  have ht : (Fintype.card (Option (Fin m)):ℝ) ≤ S := by
    rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    exact g.count
  have he := fun t : T => one_cut g hop hm hreg hu hc ha t.1.property t.2.property.1 t.2.property.2
  obtain ⟨H,hall⟩ := Classical.skolem.mp he
  have hH := fun t => (hall t).1
  have htr := fun t => (hall t).2.1
  have hf := fun t => (hall t).2.2
  obtain ⟨G,hg,hd,hg'⟩ := chooseGate g hu (u.copies m) ht H hH htr
  refine ⟨G,hg,hd,?_⟩
  have bound (t : T) : Usual μ q (11996+1) (fun x => Fits (component u m t.1.val x (G.F false)) S p t.2.val) := by
    rw [show (11996:ℕ)+1 = 11997 by decide]
    exact hf t _ (hg false) (hg' t)
  have h₀ := Usual.every (T:=T) (F:=fun t x => Fits (component u m t.1.val x (G.F false)) S p t.2.val) g.room (by decide : 100 ≤ 11996) (g.tags_le ht)
    bound
  refine h₀.mono fun x hx h₁ l hl => ⟨component_op hx (hg false) (g.field l),?_⟩
  exact fun s hs ht' => h₁ (⟨l,hl⟩,⟨s,hs,ht'⟩)

end LogRank.TangentArity.Cut
end


-- LogRank.TangentArity.Adapted
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω Y : Type} [Fintype Ω] [Fintype Y] {t : ℝ} {N j m : ℕ}

lemma cauchy (p : Law Ω) (f g : Ω → ℝ) :
    (p.E (fun x => f x * g x))^2 ≤ p.E (fun x => (f x)^2) * p.E (fun x => (g x)^2) := by
  unfold Law.E
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (p.nn _) (sq_nonneg _))
    (fun x _ => mul_nonneg (p.nn _) (sq_nonneg _)) (fun x _ => ?_)
  exact le_of_eq (by ring)

lemma from_cost (p q : Law Y) (hq : ∀ y, 0 < q y) (f : Y → ℝ) :
    (p.E f)^2 ≤ cost p q * q.E (fun x => f x ^ 2) := by
  unfold Law.E cost
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun y _ => div_nonneg (sq_nonneg _) (q.nn _))
    (fun y _ => mul_nonneg (q.nn _) (sq_nonneg _)) (fun y _ => ?_)
  have h := hq y
  field_simp
  exact le_rfl

lemma pow_mean (p : Law Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (N : ℕ) :
    p.E f ^ N ≤ p.E (fun x => f x ^ N) :=
  (convexOn_pow N).map_sum_le (fun x _ => p.nn x) p.total (fun i _ => hf i)

theorem adapted (p : Law Ω) (q : Law Y) (v : Ω → Law Y) (hq : ∀ y, 0 < q y)
    (f : Ω → Y → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (hb : ∀ y, p.E (fun x => f x y ^ (2*N)) ≤ t) :
    (p.joint v).E (fun z => f z.1 z.2) ^ (2*N) ≤ exp N * t := by
  rw [mul_comm 2 N,pow_mul]
  have hw := pow_mean (p.joint v) (fun z => f z.1 z.2) (fun _ => hf _ _) N
  refine (pow_le_pow_left₀ (pow_nonneg ((p.joint v).E_nonneg (fun z => hf z.1 z.2)) N) hw 2).trans ?_
  rw [E_joint]
  refine (p.sq_E_le _).trans ?_
  have hg (x) : ((v x).E (fun y => f x y ^ N))^2 ≤
      exp N * q.E (fun y => f x y ^ (2*N)) := by
    simp_rw [mul_comm 2 N,pow_mul]
    exact (from_cost _ _ hq _).trans (mul_le_mul_of_nonneg_right (hv x)
      (q.E_nonneg fun _ => sq_nonneg _))
  refine (p.E_mono fun x _ => hg x).trans ?_
  rw [E_mul_left,E_comm]
  exact mul_le_mul_of_nonneg_left (q.E_le_of_forall_le fun y _ => hb y) (exp_pos _).le

lemma exp_one_four : exp 1 ≤ 4 := by
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  have hh : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul hh hh (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma adapted_factorial (hj : 0 < j) (hm : j ≤ m) :
    exp N * ((2*N*j).factorial:ℝ) ≤ ((8*(N:ℝ)*m)^j)^(2*N) := by
  have he : exp N ≤ (4:ℝ)^(2*N*j) := by
    rw [← mul_one (N:ℝ),exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_four _).trans
      (pow_le_pow_right₀ (by norm_num) (by nlinarith only [hj]))
  have hf : ((2*N*j).factorial:ℝ) ≤ (2*(N:ℝ)*m)^(2*N*j) := by
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul_left (2*N) hm) _
  refine (mul_le_mul he hf (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow,show 4*(2*(N:ℝ)*m) = 8*N*m by ring,pow_right_comm,← pow_mul]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Sharp
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {ε t R : ℝ} {l m n : ℕ}

def center (l : ℕ) (ε t : ℝ) := (l:ℝ) / exp 1 * exp ((1-ε)*t/l)

lemma center_pos (hl : 0 < l) : 0 < center l ε t := by unfold center; positivity

lemma center_base (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t) :
    (l:ℝ) ≤ 4 * center l ε t := by
  have hv : 1 ≤ exp ((1-ε)*t/l) :=
    one_le_exp (div_nonneg (mul_nonneg (by linarith) ht) (by positivity))
  have hh := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (l:ℝ)/exp 1 by positivity)
  rw [mul_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right exp_one_four (by positivity)

lemma center_t (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t) :
    √t ≤ (1+2*ε) * √(center l ε t) := by
  have hc : 0 < center l ε t := center_pos hl
  have hv : (1-ε)*t ≤ center l ε t := by
    have hh := add_one_le_exp ((1-ε)*t/l - 1)
    rw [sub_add_cancel,exp_sub] at hh
    rw [div_le_div_iff₀ (by positivity) (exp_pos _)] at hh
    unfold center
    rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm (l:ℝ)]
    exact hh
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hc.le]
  have hm : 1 ≤ (1+2*ε)*(1-ε) := by nlinarith only [he,hu]
  have ha := mul_le_mul_of_nonneg_right hm ht
  have hb := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+2*ε by positivity)
  have hd : 1+2*ε ≤ (1+2*ε)^2 := by nlinarith only [he,sq_nonneg ε]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hd hc.le]

lemma center_shift (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t)
    (hr : 4*(R+4)^2 ≤ ε^2*l) :
    R + (4 + (1+ε) * √t) ≤ (1+8*ε)*√(center l ε t) := by
  have hc : 0 < center l ε t := center_pos hl
  have hh : R+4 ≤ ε*√(center l ε t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hc.le]
    linarith only [hr,mul_le_mul_of_nonneg_left (center_base hl he hu ht) (sq_nonneg ε)]
  have hm : ε + (1+ε)*(1+2*ε) ≤ 1+8*ε := by nlinarith only [he,hu]
  rw [← add_assoc]
  refine (add_le_add hh (mul_le_mul_of_nonneg_left (center_t hl he hu ht)
    (by positivity : 0 ≤ 1+ε))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)

lemma center_pow (hl : 0 < l) :
    center l ε t ^ l ≤ (l.factorial:ℝ) * exp ((1-ε)*t) := by
  unfold center
  rw [mul_pow,← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (l:ℝ) ≠ 0)]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [div_pow,← exp_nat_mul,mul_one,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) _)

lemma shift_power (hm : 0 < m) (he : 2*(m:ℝ)*ε = 1) :
    (1+8*ε)^m ≤ 256 := by
  have hp : 0 < ε := pos_of_mul_pos_right (by rw [he]; norm_num) (by positivity)
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rw [← exp_nat_mul,show (m:ℝ)*(8*ε) = (↑(4:ℕ):ℝ)*1 by push_cast; linarith only [he],
    exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_four 4).trans (by norm_num)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Absorb
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {ε t R H u : ℝ} {m n : ℕ}

lemma absorb_power (hm : 0 < m) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hev : 2*(m:ℝ)*ε = 1)
    (ht : 0 ≤ t) (hr : 4*(R+4)^2 ≤ ε^2*(↑(n*m:ℕ):ℝ))
    (hh : 0 ≤ H) (hR : 0 ≤ R) (hp : 0 ≤ u)
    (hw : u ≤ H * (R + (4 + (1+ε) * √t))^m) :
    (u^2)^n ≤ ((256 * H)^(2*n)*(n*m).factorial) * exp ((1-ε)*t) := by
  have hi := Nat.mul_pos hn hm
  let c := center (n*m) ε t
  have ha : 0 < c := center_pos hi
  have hv : u ≤ (256 * H) * √c ^ m := by
    refine hw.trans ?_
    have hs := center_shift hi he hu ht hr
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs m) hh).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm H]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (shift_power hm hev) hh) (by positivity)
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hp hv 2) n).trans ?_
  rw [mul_pow,pow_right_comm _ m 2,sq_sqrt ha.le,mul_pow,← pow_mul,← pow_mul,
    mul_comm m n,mul_assoc]
  exact mul_le_mul_of_nonneg_left (center_pow hi) (by positivity)

lemma extra_cost (hm : 0 < m) (hn : m ≤ n) : 4*(m:ℝ) ≤ ((4:ℝ)^n)^2 := by
  have hs : (m:ℝ) ≤ 4^n := by
    have h : (m:ℝ) ≤ 2^n := by exact_mod_cast (hn.trans (Nat.lt_two_pow_self (n := n)).le)
    exact h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hu : (4:ℝ) ≤ 4^n := le_self_pow₀ (by norm_num) (by omega)
  rw [sq]
  exact mul_le_mul hu hs (by positivity) (by positivity)

lemma remove_factorial (hm : 0 < m) (hn : m ≤ n) (hh : 0 ≤ H)
    (he : 2*(m:ℝ)*ε = 1)
    (hu : (↑(n*m).factorial:ℝ)/2 * u^2 ≤ ((256 * H)^(2*n)*(n*m).factorial) * (1/ε)) :
    u ≤ (1024 * H)^n := by
  have hp : 0 < ε := pos_of_mul_pos_right (by rw [he]; norm_num) (by positivity)
  rw [show 1/ε = 2*(m:ℝ) from (div_eq_iff hp.ne').mpr he.symm, mul_comm 2 n,pow_mul] at hu
  apply le_of_sq_le_sq _ (by positivity)
  have hw : u^2 ≤ (4*(m:ℝ)) * ((256 * H)^n)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n*m).factorial:ℝ))
    linarith only [hu]
  refine hw.trans ((mul_le_mul_of_nonneg_right (extra_cost hm hn) (sq_nonneg _)).trans
    (le_of_eq ?_))
  rw [← mul_pow,← mul_pow,show 4*(256*H) = 1024*H by ring]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.PolynomialTest
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω Y : Type} [Fintype A] [Fintype I] [Fintype Ω] [Fintype Y]
  [DecidableEq A] [DecidableEq I] {N L m d : ℕ} {s : Site Ω} {V : ℝ}

def scale (m N : ℕ) : ℝ := 8 * N * m

lemma scale_one (hm : 0 < m) (hN : 0 < N) : 1 ≤ scale m N := by
  have hu : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hv : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  unfold scale
  nlinarith

def direction (f : (A → I) → ℂ) := unitDual (star f)

omit [DecidableEq I] in
lemma direction_le (f : (A → I) → ℂ) : cnorm (direction f) ≤ 1 := dual_le _

omit [DecidableEq I] in
lemma split_poly (f : (A → I) → ℂ) (x : I → ℂ) :
    ‖poly f x‖ = cnorm f * ‖poly (direction f) x‖ := by
  rcases (cnorm_nn f).eq_or_lt with h|h
  · rw [← h,zero_mul]
    rw [cnorm_eq_zero.mp h.symm]
    simp [poly]
  change ‖f ⬝ᵥ word x‖ = _ * ‖direction f ⬝ᵥ word x‖
  rw [direction,unitDual,cnorm_star,star_star,smul_dotProduct,smul_eq_mul,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,mul_inv_cancel_left₀ h.ne']

theorem test_upper (hc : Circular s d) (hL : 0 < L) (hN : 0 < N)
    (hn : 2*N*m ≤ d) (ha : 0 < Fintype.card A) (hm : Fintype.card A ≤ m)
    (q : Law Y) (v : (Grid I L → Ω) → Law Y) (hq : ∀ y, 0 < q y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (f : Y → (A → I) → ℂ) (hf : ∀ y, cnorm (f y) ≤ 1) :
    ((draws s I L).joint v).E (fun z => ‖poly (f z.2) (gaussian s z.1)‖^2) ≤
      (scale m N ^ Fintype.card A)^2 := by
  have hu := adapted (draws s I L) q v hq
    (fun x y => ‖poly (f y) (gaussian s x)‖^2) (fun _ _ => sq_nonneg _) hv
    (fun y => upper _ (hf y) hc ((Nat.mul_le_mul_left (2*N) hm).trans hn) hL)
  have hh := le_of_pow_le_pow_left₀ (by positivity : 2*N ≠ 0)
    (by positivity) (hu.trans (adapted_factorial ha hm))
  refine hh.trans ?_
  exact le_self_pow₀ (one_le_pow₀ (scale_one (ha.trans_le hm) hN)) (by decide)

theorem test (hc : Circular s d) (hL : 0 < L) (hN : 0 < N)
    (hn : 2*N*m ≤ d) (ha : 0 < Fintype.card A) (hm : Fintype.card A ≤ m)
    (q : Law Y) (v : (Grid I L → Ω) → Law Y) (hq : ∀ y, 0 < q y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (f : Y → (A → I) → ℂ) (hV : 0 ≤ V) (hf : ∀ x, (v x).E (fun y => cnorm (f y)^2) ≤ V^2) :
    ((draws s I L).joint v).E (fun z => ‖poly (f z.2) (gaussian s z.1)‖) ≤
      V * scale m N ^ Fintype.card A := by
  have hv' : 0 ≤ scale m N := (zero_le_one.trans (scale_one (ha.trans_le hm) hN))
  apply le_of_sq_le_sq _ (by positivity)
  simp_rw [split_poly (f _)]
  rw [mul_pow]
  let p := (draws s I L).joint v
  refine (cauchy p (fun z => cnorm (f z.2))
    (fun z => ‖poly (direction (f z.2)) (gaussian s z.1)‖)).trans ?_
  have ht := test_upper hc hL hN hn ha hm q v hq hv (fun y => direction (f y))
    (fun y => direction_le (f y))
  exact mul_le_mul (by rw [E_joint]; exact E_le_of_forall_le _ fun x _ => hf x)
    ht (p.E_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Selector
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {M L d : ℕ} {s : Site Ω}
  {H B : ℝ} {f : (A → I) → ℂ} {S : Finset A}

def trials (A : Type) [Fintype A] (L : ℕ) := Fintype.card A * L

def radius (A : Type) [Fintype A] (B : ℝ) (L : ℕ) :=
  (8 * (Fintype.card A:ℝ)) * B * scale (Fintype.card A) (trials A L)

structure Smooth (A : Type) [Fintype A] (s : Site Ω) (M L d : ℕ) (B : ℝ) : Prop where
  circ : Circular s d
  mesh : 0 < M
  length : 0 < L
  size : 16*Fintype.card A*B^2 ≤ (L:ℝ)
  degree : 2*trials A L*Fintype.card A ≤ d
  slots : 0 < Fintype.card A
  bound : 1 ≤ B

omit [DecidableEq A] in
lemma Smooth.positive (h : Smooth A s M L d B) :
    0 < trials A L := Nat.mul_pos h.slots h.length

omit [DecidableEq A] in
lemma Smooth.scale_pos (h : Smooth A s M L d B) :
    0 < scale (Fintype.card A) (trials A L) :=
  zero_lt_one.trans_le (scale_one h.slots h.positive)

omit [DecidableEq A] in
lemma Smooth.radius_pos (h : Smooth A s M L d B) : 0 < radius A B L := by
  have ht := h.scale_pos
  have hb := zero_lt_one.trans_le h.bound
  have hm := h.slots
  unfold radius
  positivity

theorem Smooth.selector (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hS : S.Nonempty) (x : (Grid I M → Ω) → Ball I) :
    (draws s I M).E (fun z => ‖poly (jet f S (x z).val) (gaussian s z)‖) ≤
      (2*H*B^S.card) * scale (Fintype.card A) (trials A L)^S.card := by
  let q := (base I L).samples A
  let v (z) := (tilt L (x z)).samples A
  let g (z : A → Cloud I L) := part f S (point ∘ z)
  have hq : ∀ y, 0 < q y := full_samples _ full_base
  have hp : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact card_pos.mpr hS
  have hm : Fintype.card S ≤ Fintype.card A := by rw [Fintype.card_coe]; exact card_le_univ S
  have hv (z) : cost (v z) q ≤ exp (trials A L) := cost_sample _ _ _
  have hb := zero_lt_one.trans_le h.bound
  have hw := test h.circ h.mesh h.positive h.degree hp hm q v hq hv g
    (show 0 ≤ 2*H*B^S.card by positivity) (fun z => hf.second hS h.length h.size (x z))
  rw [Fintype.card_coe,E_joint] at hw
  refine le_trans ?_ hw
  refine Law.E_mono _ fun z _ => ?_
  rw [← smooth_mean f S (x z) h.length]
  exact norm_meanC_le _ _

def Bad (f : (A → I) → ℂ) (H R : ℝ) (S : Finset A) (g : I → ℂ) : Prop :=
  ∃ x : Ball I, H*R^S.card < ‖poly (jet f S x.val) g‖

theorem Smooth.bad_prob (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) (hS : S.Nonempty) :
    (draws s I M).prob (fun z => Bad f H (radius A B L) S (gaussian s z)) ≤
      2*(1/(8*Fintype.card A : ℝ))^S.card := by
  have hx (z : Grid I M → Ω) : ∃ x : Ball I,
      Bad f H (radius A B L) S (gaussian s z) →
        H*(radius A B L)^S.card ≤ ‖poly (jet f S x.val) (gaussian s z)‖ := by
    by_cases h : Bad f H (radius A B L) S (gaussian s z)
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx.le⟩
    exact ⟨⟨0,by rw [cnorm_zero]; exact zero_le_one⟩,fun hg => (h hg).elim⟩
  choose x hx using hx
  have hw := Stretched.prob_markov (draws s I M)
    (fun z => norm_nonneg (poly (jet f S (x z).val) (gaussian s z))) _
    (fun z _ => hx z)
  refine le_of_mul_le_mul_left ((hw.trans (h.selector hh hf hS x)).trans
    (le_of_eq ?_)) (mul_pos hh (pow_pos h.radius_pos _))
  rw [radius,mul_pow,mul_pow,div_pow,one_pow]
  have h₀ : (8*Fintype.card A:ℝ)^S.card ≠ 0 := by have := h.slots; positivity
  field_simp

def Good (f : (A → I) → ℂ) (H R : ℝ) (g : I → ℂ) : Prop :=
  ∀ S : Finset A, S.Nonempty → ∀ x : Ball I, ‖poly (jet f S x.val) g‖ ≤ H*R^S.card

lemma nonempty_sum (A : Type) [Fintype A] [DecidableEq A] (r : ℝ) :
    (∑ S ∈ (univ : Finset (Finset A)).erase ∅, r^S.card) =
      (r+1)^Fintype.card A - 1 := by
  have h := sum_powers (univ : Finset A) r
  rw [powerset_univ,card_univ,← sum_erase_add _ _ (mem_univ ∅),card_empty,pow_zero] at h
  exact eq_sub_iff_add_eq.mpr h

theorem Smooth.good (h : Smooth A s M L d B) (hh : 0 < H)
    (hf : JetBound f H B) :
    1/2 ≤ (draws s I M).prob (fun z => Good f H (radius A B L) (gaussian s z)) := by
  let p := draws s I M
  let R := radius A B L
  let m := (Fintype.card A:ℝ)
  let r := 1/(8*m)
  have hm : 0 < m := Nat.cast_pos.mpr h.slots
  have hr : m*r = 1/8 := by unfold r; field_simp
  have hw : (r+1)^Fintype.card A ≤ 5/4 := by
    refine (pow_le_pow_left₀ (by unfold r; positivity) (add_one_le_exp r) _).trans ?_
    rw [← exp_nat_mul,hr]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hp : p.prob (fun z => ¬ Good f H R (gaussian s z)) ≤ 1/2 := by
    let T := (univ : Finset (Finset A)).erase ∅
    let F (S : Finset A) (z : Grid I M → Ω) := Bad f H R S (gaussian s z)
    refine (p.prob_mono (Q := fun z => ∃ S ∈ T, F S z) ?_).trans
      ((Stretched.prob_union p T F).trans ?_)
    · intro z hz
      unfold Good at hz
      push Not at hz
      obtain ⟨S,hS,x,hx⟩ := hz
      exact ⟨S,mem_erase.mpr ⟨hS.ne_empty,mem_univ _⟩,x,hx⟩
    refine le_trans (b := ∑ S ∈ T, 2*r^S.card) ?_ ?_
    · exact sum_le_sum fun S hS => h.bad_prob hh hf (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
    · rw [← mul_sum,nonempty_sum]
      linarith only [hw]
  rw [Stretched.prob_not] at hp
  change 1/2 ≤ p.prob (fun z => Good f H R (gaussian s z))
  linarith only [hp]

end LogRank.TangentArity.Transport
end
