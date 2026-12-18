import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.XRegular
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Leading
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BaseRank

namespace FullMoment.Kummer
open Polynomial Finset Dwork FullMoment.Forms FullMoment.Connection FullMoment.Affine Filter
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {b : ι → K} {q v : Polynomial K}

def missing (b : ι → K) (i : ι) : Polynomial K := ∏ j ∈ univ.erase i, (X+C (b j))

lemma missing_factor (b : ι → K) (i : ι) : rootProd b = (X+C (b i))*missing b i :=
  (mul_prod_erase univ (fun j => X+C (b j)) (mem_univ i)).symm

lemma missing_norm (h : ∀ i j, i ≠ j → ‖b i-b j‖ = 1) (i : ι) :
    ‖(missing b i).eval (-b i)‖ = 1 := by
  rw [missing,eval_prod,norm_prod]
  refine prod_eq_one fun j hj => ?_
  rw [eval_add,eval_X,eval_C,add_comm,← sub_eq_add_neg]
  exact h j i (mem_erase.mp hj).1

lemma missing_other (b : ι → K) (i j : ι) (h : j ≠ i) :
    (missing b j).eval (-b i) = 0 := by
  rw [missing,eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    (by rw [eval_add,eval_X,eval_C,neg_add_cancel])

lemma recovered (hb : ∀ i, ‖b i‖ ≤ 1) (h : ∀ i j, i ≠ j → ‖b i-b j‖ = 1)
    (hq : q.natDegree < Fintype.card ι) (hv : ∀ i, ‖q.eval (-b i)‖ ≤ 1) : Bound q 1 := by
  let c (i : ι) := q.eval (-b i) / (missing b i).eval (-b i)
  have hi : Function.Injective (fun i => -b i) := by
    intro i j he
    by_contra hn
    have hz := h i j hn
    rw [neg_injective he,sub_self,norm_zero] at hz
    exact zero_ne_one hz
  have hq' : q = ∑ i, C (c i)*missing b i := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ hi (fun i => ?_) (max_lt hq ?_)
    · rw [eval_finsetSum,sum_eq_single i]
      · have hm : (missing b i).eval (-b i) ≠ 0 :=
          norm_pos_iff.mp (by rw [missing_norm h i]; exact zero_lt_one)
        rw [eval_mul,eval_C]
        exact (div_mul_cancel₀ _ hm).symm
      · intro j _ hj
        rw [eval_mul,missing_other b i j hj,mul_zero]
      · simp
    · refine lt_of_le_of_lt ?_ (Nat.sub_lt (Nat.zero_lt_of_lt hq) (by decide : 0 < 1))
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [missing,natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
      simp
  rw [hq']
  intro n
  rw [finsetSum_coeff]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  have hc : ‖c i‖ ≤ 1 := by
    unfold c
    rw [norm_div,missing_norm h i,div_one]
    exact hv i
  exact (Bound.mul_left (Bound.const hc)
    (Bound.prod _ _ fun j _ => Bound.var.add (Bound.const (hb j)))) n

lemma bounded_low (hb : ∀ i, ‖b i‖ ≤ 1) (h : ∀ i j, i ≠ j → ‖b i-b j‖ = 1)
    (hq : q.natDegree < Fintype.card ι)
    (hp : Bound (formOp (rootProd b) 1 q + (rootProd b)^1 * v) 1) : Bound v 1 := by
  have hq' : Bound q 1 := by
    refine recovered hb h hq (fun i => ?_)
    have ht := hp.eval_le (show ‖-b i‖ ≤ 1 by rw [norm_neg]; exact hb i)
    have he : (rootProd b).eval (-b i) = 0 := by
      rw [missing_factor b i,eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]
    have hd : (derivative (rootProd b)).eval (-b i) = (missing b i).eval (-b i) := by
      rw [missing_factor b i,derivative_mul,map_add,derivative_X,derivative_C,add_zero,one_mul,
        eval_add,eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul,add_zero]
    have hh : ‖(1/2 - (1:K))‖ = 1 := by
      rw [show (1/2 - (1:K)) = -(1/2) by ring,norm_neg,norm_div,norm_one,norm_two_K,div_one]
    simpa only [formOp,pow_one,eval_add,eval_mul,eval_C,he,hd,zero_mul,zero_add,add_zero,
      norm_mul,missing_norm h i,Nat.cast_one,hh,one_mul] using ht
  have hG := rootProd_bound hb
  have hh := hp.sub (hG.formOp_bound hq' 1)
  rw [add_sub_cancel_left,pow_one] at hh
  exact Bound.cancel_monic hG (rootProd_monic b) hh

end
end FullMoment.Kummer

namespace FullMoment.Kummer
open Polynomial Finset Dwork FullMoment.Forms FullMoment.Connection FullMoment.Affine Filter
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {b : ι → Poly} {p q v : BiPoly}

lemma bounded_residue (hb : Function.Injective b)
    (hq : q.natDegree < Fintype.card ι)
    (heq : p = kov (biRoots (liftUni ∘ b)) 1 q + biRoots (liftUni ∘ b) * v)
    (hp : ∀ i, Bound (p.coeff i) 1) :
    ∀ i, Bound (v.coeff i) 1 := by
  let G := biRoots (liftUni ∘ b)
  have heq' : p = kov G 1 q + G^1*v := by rw [pow_one]; exact heq
  apply cofinite_to_coeff
  filter_upwards [eval_lift_separated hb] with x hx
  have ht := norm_teichLift_le_one (p := 3) x
  let t := teichLift 3 x
  have htp : Bound (atT t p) 1 := by
    intro i
    rw [atT_coeff]
    exact Bound.eval_le (hp i) ht
  have htq : (atT t q).natDegree < Fintype.card ι := natDegree_map_le.trans_lt hq
  refine bounded_low (fun i => eval_lift_le (b i) ht) hx htq ?_
  rw [atT_eq heq' t,show atT t G = rootProd (fun i => (liftUni (b i)).eval t)
    from atT_roots b t,smul_eq_C_mul,← mul_assoc] at htp
  exact htp

lemma coefficient_dt {G : BiPoly} {c : ℕ} (hG : GoodPoly c (c*G.natDegree) G)
    {S : Polynomial K} (hs : Bound S 1) (j i : ℕ) :
    Bound ((C S * (halfShift 1 • (dt G * X^j))).coeff i) 1 := by
  rw [coeff_C_mul,AddMonoidAlgebra.coeff_smul_apply]
  apply Bound.mul_left hs
  have hh : ‖halfShift 1‖ = 1 := by
    rw [halfShift,Nat.cast_one,show (1/2 - (1:K)) = -(1/2) by ring,norm_neg,
      norm_div,norm_one,norm_two_K,div_one]
  intro n
  rw [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,norm_mul,hh,one_mul,coeff_mul_X_pow']
  split
  · rw [dt_coeff]
    exact Bound.deriv (hG.norm _) n
  · simp

lemma column_integral (hb : Function.Injective b) {c : ℕ}
    (hG : GoodPoly c (c*(biRoots (liftUni ∘ b)).natDegree) (biRoots (liftUni ∘ b)))
    {S : Polynomial K} (hs : Bound S 1) (j : ℕ)
    (hq : q.natDegree < (biRoots (liftUni ∘ b)).natDegree)
    (he : C S * (halfShift 1 • (dt (biRoots (liftUni ∘ b)) * X^j)) =
      kov (biRoots (liftUni ∘ b)) 1 q + biRoots (liftUni ∘ b)*v) :
    ∀ i, Bound (v.coeff i) 1 :=
  bounded_residue hb (lt_of_lt_of_eq hq (roots_degree _)) he (coefficient_dt hG hs j)

end
end FullMoment.Kummer

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection FullMoment.Forms.Koszul

open FullMoment.Kummer

lemma XRegular.uniform_integral {ι : Type} [Fintype ι] {b : ι → Poly}
    (hb : Function.Injective b) (hG : G = biRoots (liftUni ∘ b))
    (h : XRegular he c) (hg : 1 < G.natDegree)
    {S : Polynomial K} (hs : Separator G S) (hs₁ : Bound S 1) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, (∀ j i, Bound ((u j).coeff i) 1) ∧
      ∀ {I J : Type} {d : I → ℕ} {D : Polynomial K}
      {hd : Mono D} (hx : ExactX (lineDeg d) G he hd)
      {E : J → Module.End K (oc (stdDeg (lineDeg d) G.natDegree D))} {i t : J}
      (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
      {π : K} {M : ℕ}, (∀ x, (E t x).val = standardHDT π G he hd M x.val) →
      ∀ v : oc (xDeg (lineDeg d) G.natDegree D),
        plainPoly hd S (reducedOp E (hx.complement hF) t v).val =
          plainPoly hd S (plainT hd v.val + xTwist π hd G.natDegree M v.val) +
          xMatrix hd G.natDegree u v.val := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  refine ⟨u,?_,?_⟩
  · intro j
    subst G
    exact column_integral hb h.good hs₁ j.val (hq j) (hr j)
  intro I J d D hd hx E i t hF π M ht v
  obtain ⟨f,hf,hft⟩ := hx.decompose hF t v
  rw [ht] at hft
  let g := ∑ j, xSeries hd G.natDegree 0 (q j) (xRow G.natDegree j v.val)
  have hv : OC (xDeg (lineDeg d) G.natDegree D) v.val := v.property
  have hg' : OC (stdDeg (lineDeg d) G.natDegree D) g :=
    (Koszul.oc (stdDeg (lineDeg d) G.natDegree D)).sum_mem fun j _ =>
      h.series_oc hd (xRow_oc hv j) (hq j) 0
  apply h.compare hd hx (xPlain_oc hd S hf) hg'
  have hz := congrArg (plainPoly hd S) (hft.trans (xEmbed_twist hd π M v.val))
  rw [xPlain_add,xPlain_add,h.dx_poly hd hf,xEmbed_poly,xEmbed_poly,
    h.residual hd S hv q u hq hu hr] at hz
  rw [hz,xPlain_add,xMatrix,embed_add,embed_add,embed_add]
  unfold g
  abel


end
end FullMoment.Affine

namespace FullMoment.Affine.HVar.TBlock
open Polynomial Filter Topology Finset Dwork FullMoment.Kummer FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
  {f g : UVCore I D → K}

lemma unshift_size (hb : ∀ i, 0 < b i) (hr : 1 ≤ ρ)
    (hf : Size (wt b ρ D.natDegree) f L) (N : ℕ) :
    Size (wt b ρ D.natDegree) (fun u => f (u.1,u.2+N)) (ρ^N * L) := by
  intro u
  apply size_lift hb hr hf u (u.1,u.2+N) N rfl
  by_cases hz : 0 ≤ u.2
  · simp only [deg,ite_eq_left hz,ite_eq_left (show 0 ≤ u.2+↑N by omega)]
    have := Nat.mul_le_mul_left D.natDegree (show u.2.toNat ≤ (u.2+↑N).toNat by omega)
    omega
  · simp only [deg,ite_eq_right hz]
    split <;> omega

lemma poly_scaled {P : Polynomial K} {B : ℝ} (hB : 0 ≤ B) (hp : Bound P B)
    (hb : ∀ i, 0 < b i) (hr : 1 ≤ ρ) (hL : 0 ≤ L) (hf : Size (wt b ρ D.natDegree) f L) :
    Size (wt b ρ D.natDegree) (plainPoly hd P f) (B * (ρ^P.natDegree * L)) := by
  intro u
  have hw := wt_pos hb (zero_lt_one.trans_le hr) u
  have hρ := zero_le_one.trans hr
  rw [plainPoly,Finset.sum_apply,← le_div_iff₀ hw]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  rw [le_div_iff₀ hw,Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  refine mul_le_mul (hp k) ?_ (by positivity) hB
  exact ((plain_op hd hb hr).iter_size hL hf k u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (Nat.le_of_lt_succ (mem_range.mp hk))) hL)

lemma shifted_op_scaled {P : Polynomial K} {B : ℝ} (hB : 0 ≤ B) (hp : Bound P B)
    (hb : ∀ i, 0 < b i) (hr : 1 ≤ ρ) (N : ℕ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (B * ρ^(N + P.natDegree)) (shifted hd P N) := by
  have hρ := zero_le_one.trans hr
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y _ _
    funext z
    rw [shifted,xPlain_add]
    rfl
  · intro a x _
    funext z
    rw [shifted,xPlain_const]
    rfl
  · intro A x hA hx
    have h := unshift_size hb hr (poly_scaled hd hB hp hb hr hA hx) N
    rwa [show ρ ^ N * (B * (ρ ^ P.natDegree * A)) = B * ρ^(N + P.natDegree) * A by
      rw [pow_add];ring] at h

lemma plainT_op (hb : ∀ i, 0 < b i) (hr : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^(D.natDegree+1)) (plainT hd) := by
  have hρ := zero_lt_one.trans_le hr
  have ht := band_plainT (fun _ : I => 0) hd
  refine ⟨by positivity,fun {_ _} _ _ => ht.add _ _,fun a {_} _ => ht.smul a _,?_⟩
  intro A x hA hx
  have hl : Size (wt b ρ D.natDegree) (plainLog D x) A := by
    intro z
    rw [plainLog,norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))
      (wt_pos hb hρ z).le).trans (hx z)
  have h₁ := unshift_size hb hr (poly_size hd (deriv_norm hd.norm) hb hr hA hl) 1
  rw [← mul_assoc,← pow_add] at h₁
  have h₂ := h₁.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (show 1 + (derivative D).natDegree ≤ D.natDegree+1 by
      have := natDegree_derivative_le D; omega)) hA)
  apply Size.add _ h₂ (wt_pos hb hρ)
  intro z
  rw [plainLower]
  split
  · rename_i h
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _))
        (wt_pos hb hρ z).le).trans ?_
    apply size_lift hb hr hx z ((z.1.1,⟨z.1.2.val+1,h⟩),z.2) _ rfl
    unfold deg
    split <;> simp only <;> omega
  · rw [norm_zero,zero_mul]; positivity


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Polynomial Filter Topology Finset Dwork FullMoment.Kummer FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
  {f g : UVCore I D → K}

variable {d : I → ℕ} {N : ℕ} {S U : Polynomial K}

def invS (S U : Polynomial K) (N : ℕ) (f : UVCore I D → K) : UVCore I D → K :=
  neumann (shifted hd (D^N-S*U) N) (shifted hd U N f)

lemma shrink (hr : 1 < ρ) {k : ℕ} (hk : ρ^(k+1) ≤ 3) :
    1/3 * ρ^k < 1 := by
  have hh : ρ^k < 3 := (pow_lt_pow_right₀ hr (Nat.lt_succ_self _)).trans_le hk
  linarith

lemma invS_op (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (hb : ∀ i, 0 < b i) (hr : 1 < ρ) (hk : ρ^(N+(D^N-S*U).natDegree+1) ≤ 3) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^(N+U.natDegree)) (invS hd S U N) := by
  have h := shifted_op_scaled hd (by norm_num) he hb hr.le N
  have hi := (h.neumann_op (wt_pos hb (zero_lt_one.trans hr)) (shrink hr hk)).comp
    (shifted_op_scaled hd zero_le_one hu hb hr.le N)
  rw [one_mul,one_mul] at hi
  exact hi

lemma wt_dom (hf : OC (uvDeg d D) f) (k : ℕ) :
    ∃ R : ℝ, 1 < R ∧ R^k ≤ 3 ∧ Dom (wt (fun i => R^d i) R D.natDegree) f := by
  obtain ⟨r,C,hr,hr1,hC,hf⟩ := hf
  have ht : Tendsto (fun z : ℝ => r*z^(D.natDegree+1)) (𝓝[>] 1) (𝓝 (r*1^(D.natDegree+1))) :=
    (tendsto_const_nhds.mul (tendsto_id.pow (D.natDegree+1))).mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun z : ℝ => z^k) (𝓝[>] 1) (𝓝 (1^k)) :=
    (tendsto_id.pow k).mono_left nhdsWithin_le_nhds
  obtain ⟨R,⟨hR,hR'⟩,hk⟩ := (((show ∀ᶠ z : ℝ in 𝓝[>] 1, 1 < z from self_mem_nhdsWithin) |>.and
    (ht.eventually (gt_mem_nhds (by simpa using hr1 : r*1^(D.natDegree+1) < 1)))).and
    (ht'.eventually (gt_mem_nhds (by norm_num : (1:ℝ)^k < 3)))).exists
  change 1 < R at hR
  have hr' := zero_lt_one.trans hR
  refine ⟨R,hR,hk.le,C,hC,fun z => ?_⟩
  rw [wt,← pow_add]
  refine (mul_le_mul_of_nonneg_right (hf z) (pow_nonneg hr'.le _)).trans ?_
  rw [mul_assoc]
  apply mul_le_of_le_one_right hC
  have hdeg : d z.1.1 + deg z.1.2 z.2 ≤ (D.natDegree+1)*uvDeg d D z := by
    simp only [uvDeg,laurentDeg,frontDeg,deg,Nat.succ_mul,Nat.mul_add]
    split
    · have := Nat.mul_le_mul_left D.natDegree (show z.2.toNat ≤ z.2.natAbs by omega)
      omega
    · omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le hdeg) (pow_nonneg hr.le _)).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) hR'.le

include hd in
lemma wt_oc (hr : 1 < ρ) (hf : Dom (wt (fun i => ρ^d i) ρ D.natDegree) f) :
    OC (uvDeg d D) f := by
  obtain ⟨C,hC,hf⟩ := hf
  have hρ := zero_lt_one.trans hr
  refine ⟨ρ⁻¹,C*ρ^D.natDegree,by positivity,inv_lt_one_of_one_lt₀ hr,by positivity,fun z => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf z) (pow_nonneg hρ.le _))
  rw [mul_assoc,wt,← pow_add,← pow_add]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le ?_) (norm_nonneg _)
  simp only [uvDeg,laurentDeg,frontDeg,deg]
  split
  · have := Nat.le_mul_of_pos_left z.2.toNat hd.pos
    omega
  · have := z.1.2.isLt
    omega

lemma invS_fix (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3)) (hf : OC (uvDeg d D) f) :
    OC (uvDeg d D) (invS hd S U N f) ∧
      invS hd S U N f = shifted hd U N f + shifted hd (D^N-S*U) N (invS hd S U N f) := by
  obtain ⟨R,hR,hk,hf'⟩ := wt_dom hf (N+(D^N-S*U).natDegree+1)
  have hb : ∀ i, 0 < R^d i := fun i => pow_pos (zero_lt_one.trans hR) _
  have h := shifted_op_scaled hd (by norm_num) he hb hR.le N
  exact ⟨wt_oc hd hR ((invS_op hd hu he hb hR hk).dom hf'),
    h.neumann_fix (wt_pos hb (zero_lt_one.trans hR)) (shrink hR hk)
      ((shifted_op_scaled hd zero_le_one hu hb hR.le N).dom hf')⟩

end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Polynomial Filter Topology Finset Dwork FullMoment.Kummer FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
  {f g : UVCore I D → K}

open GermExpansion hiding shifted S
variable {d : I → ℕ} {N : ℕ} {S U : Polynomial K}

lemma oc_shifted (P : Polynomial K) (n : ℕ) (hf : OC (uvDeg d D) f) :
    OC (uvDeg d D) (shifted hd P n f) := by
  rw [shifted_iter]
  induction n with
  | zero => exact xPlain_oc hd P hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact oc_unshift ih

lemma asSer_shifted (o : Center D) (P : Polynomial K) (n : ℕ) (hf : OC (uvDeg d D) f) (i : I) :
    expandAt o D ^ n * asSer o (shifted hd P n f) i = expandAt o P * asSer o f i := by
  induction n with
  | zero => rw [shifted_iter,Function.iterate_zero_apply,pow_zero,one_mul,asSer_poly o hd hf]
  | succ n ih =>
    rw [shifted_iter,Function.iterate_succ_apply',← shifted_iter,asSer_unshift o hd (oc_shifted hd P n hf),
      pow_succ,← mul_assoc, mul_assoc _ (expandAt o D),← zterm_one,← zterm_add,add_neg_cancel,
      show zterm o 0 = 1 by simpa using zterm_nat o 0,mul_one,zterm_one,ih]

include hd in
lemma expand_ne_zero (o : Center D) (he : Bound (D^N-S*U) (1/3)) : expandAt o U ≠ 0 := by
  intro h
  have hb : Bound U 0 := expand_cancel o U (fun i => by simp [h])
  have hu : U = 0 := by
    ext n
    simpa using norm_le_zero_iff.mp (hb n)
  rw [hu,mul_zero,sub_zero] at he
  have ha := he (D^N).natDegree
  rw [(hd.monic.pow N).coeff_natDegree,norm_one] at ha
  norm_num at ha

lemma invS_right (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3)) (hf : OC (uvDeg d D) f) :
    plainPoly hd S (invS hd S U N f) = f := by
  obtain ⟨o⟩ := center_exists hd
  obtain ⟨hZ,hfix⟩ := invS_fix hd hu he hf
  apply sub_eq_zero.mp
  apply asSer_injective o hd (show OC (uvDeg d D) (plainPoly hd S (invS hd S U N f) - f) from (xPlain_oc hd S hZ).sub hf)
  intro i
  rw [asSer_sub o hd (xPlain_oc hd S hZ) hf,asSer_poly o hd hZ]
  have hh := congrArg (fun v => expandAt o D ^ N * asSer o v i) hfix
  have hsub : expandAt o (D^N - S * U) =
      expandAt o D ^ N - expandAt o S * expandAt o U := by
    rw [← expand_pow, ← expand_mul]
    simp only [expandAt,map_sub,Polynomial.coe_sub]
  rw [asSer_add o hd (oc_shifted hd U N hf) (oc_shifted hd _ N hZ),mul_add,
    asSer_shifted hd o U N hf,asSer_shifted hd o _ N hZ,hsub] at hh
  apply mul_left_cancel₀ (expand_ne_zero hd o he)
  rw [mul_zero]
  linear_combination hh

lemma invS_solution (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (hf : OC (uvDeg d D) f) (h : plainPoly hd S f = g) :
    f = invS hd S U N g := by
  obtain ⟨o⟩ := center_exists hd
  have hg := h ▸ xPlain_oc hd S hf
  have hz := (invS_fix hd hu he hg).1
  apply sub_eq_zero.mp
  apply asSer_injective o hd (show OC (uvDeg d D) (f - invS hd S U N g) from hf.sub hz)
  intro i
  have he' : Bound (D^N-U*S) (1/3) := by rw [mul_comm U]; exact he
  apply mul_left_cancel₀ (expand_ne_zero hd o he')
  rw [asSer_sub o hd hf hz,mul_sub,← asSer_poly o hd hf,← asSer_poly o hd hz,
    h,invS_right hd hu he hg,sub_self,mul_zero]

end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Polynomial Filter Topology Finset Dwork FullMoment.Kummer FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
  {f g : UVCore I D → K}

variable {d : I → ℕ} {N e : ℕ} {S U : Polynomial K} {A : Fin (e-1) → BiPoly}

def rowDegree (e : ℕ) (A : Fin (e-1) → BiPoly) : ℕ :=
  ∑ j, ∑ r : Fin (e-1), ((A j).coeff r.val).natDegree

lemma rowDegree_le (j r : Fin (e-1)) :
    ((A j).coeff r.val).natDegree ≤ rowDegree e A := by
  unfold rowDegree
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))
  exact single_le_sum (f := fun t : Fin (e-1) => ((A j).coeff t.val).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ r)

def xWt (e : ℕ) (b : I → ℝ) (ρ : ℝ) (D : Polynomial K) : XCore I e D → ℝ :=
  wt (fun z : I × Fin (e-1) => b z.1) ρ D.natDegree

lemma xMatrix_op (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hb : ∀ i, 0 < b i) (hr : 1 ≤ ρ) :
    Op (xWt e b ρ D) (xWt e b ρ D) (ρ^rowDegree e A) (xMatrix hd e A) := by
  have hρ := zero_lt_one.trans_le hr
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y _ _
    have hx (j : Fin (e-1)) : xRow e j (x+y) = xRow e j x + xRow e j y := rfl
    funext z
    simp only [xMatrix,Pi.add_apply,Finset.sum_apply,rowAct,hx,xPlain_add,sum_add_distrib]
  · intro a x _
    have hx (j : Fin (e-1)) : xRow e j (a • x) = a • xRow e j x := rfl
    funext z
    simp only [xMatrix,Pi.smul_apply,Finset.sum_apply,rowAct,hx,xPlain_const,smul_sum]
  · intro C x hC hx z
    have hw : 0 < xWt e b ρ D z := wt_pos (fun p : I × Fin (e-1) => hb p.1) hρ z
    rw [← le_div_iff₀ hw,xMatrix,Finset.sum_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    have hj : Size (wt b ρ D.natDegree) (xRow e j x) C :=
      fun u => hx (((u.1.1,j),u.1.2),u.2)
    rw [le_div_iff₀ hw]
    exact (poly_size hd (ha j z.1.1.2.val) hb hr hC hj ((z.1.1.1,z.1.2),z.2)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (rowDegree_le j z.1.1.2)) hC)

def liftedX (S U : Polynomial K) (N e : ℕ) (A : Fin (e-1) → BiPoly)
    (x : XCore I e D → K) : XCore I e D → K :=
  invS hd S U N (xMatrix hd e A x)

def regularX (S U : Polynomial K) (N e : ℕ) (A : Fin (e-1) → BiPoly)
    (x : XCore I e D → K) : XCore I e D → K :=
  plainT hd x + liftedX hd S U N e A x

def regDegree (D S U : Polynomial K) (N e : ℕ) (A : Fin (e-1) → BiPoly) : ℕ :=
  N+(D^N-S*U).natDegree+1 + (N+U.natDegree+rowDegree e A) + (D.natDegree+1)

lemma liftedX_op (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hb : ∀ i, 0 < b i) (hr : 1 < ρ) (hk : ρ^regDegree D S U N e A ≤ 3) :
    Op (xWt e b ρ D) (xWt e b ρ D) (ρ^regDegree D S U N e A) (liftedX hd S U N e A) := by
  have hb' : ∀ p : I × Fin (e-1), 0 < b p.1 := fun p => hb p.1
  have hk' : ρ^(N+(D^N-S*U).natDegree+1) ≤ 3 :=
    (pow_le_pow_right₀ hr.le (by unfold regDegree; omega)).trans hk
  have h := (invS_op hd hu he hb' hr hk').comp (xMatrix_op hd ha hb hr.le)
  rw [← pow_add] at h
  exact h.mono (pow_le_pow_right₀ hr.le (by unfold regDegree; omega))

lemma regularX_op (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1)
    (hb : ∀ i, 0 < b i) (hr : 1 < ρ) (hk : ρ^regDegree D S U N e A ≤ 3) :
    Op (xWt e b ρ D) (xWt e b ρ D) (ρ^regDegree D S U N e A) (regularX hd S U N e A) := by
  have hb' : ∀ p : I × Fin (e-1), 0 < b p.1 := fun p => hb p.1
  exact ((plainT_op hd hb' hr.le).plus (liftedX_op hd hu he ha hb hr hk)
    (wt_pos hb' (zero_lt_one.trans hr))).mono (max_le
      (pow_le_pow_right₀ hr.le (by unfold regDegree; omega)) le_rfl)

end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Polynomial Filter Topology Finset Dwork FullMoment.Kummer FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
  {f g : UVCore I D → K}

variable {J : Type}

lemma invS_local (S U : Polynomial K) (N : ℕ) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (a : K) (h : ∀ s m, f ((i,s),m) = a * g ((j,s),m)) (s m) :
    invS hd S U N f ((i,s),m) = a * invS hd S U N g ((j,s),m) := by
  simp only [invS,neumann]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  induction n generalizing s m with
  | zero => exact xPlain_local hd U f g i j a h s (m+N)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact xPlain_local hd (D^N-S*U) _ _ i j a ih s (m+N)

lemma liftedX_local (S U : Polynomial K) (N e : ℕ) (A : Fin (e-1) → BiPoly)
    (x : XCore I e D → K) (y : XCore J e D → K)
    (i : I) (j : J) (a : K) (h : ∀ r s m, x (((i,r),s),m) = a * y (((j,r),s),m)) (r s m) :
    liftedX hd S U N e A x (((i,r),s),m) = a * liftedX hd S U N e A y (((j,r),s),m) := by
  refine invS_local hd S U N _ _ (i,r) (j,r) a ?_ s m
  intro s m
  simp only [xMatrix,Finset.sum_apply,mul_sum]
  exact sum_congr rfl fun t _ =>
    xPlain_local hd ((A t).coeff r.val) (xRow e t x) (xRow e t y) i j a (h t) s m

lemma regularX_local (S U : Polynomial K) (N e : ℕ) (A : Fin (e-1) → BiPoly)
    (x : XCore I e D → K) (y : XCore J e D → K)
    (i : I) (j : J) (a : K) (h : ∀ r s m, x (((i,r),s),m) = a * y (((j,r),s),m)) (r s m) :
    regularX hd S U N e A x (((i,r),s),m) = a * regularX hd S U N e A y (((j,r),s),m) := by
  rw [regularX,regularX,Pi.add_apply,Pi.add_apply,mul_add,
    xPlain_t hd x y (i,r) (j,r) a (h r),liftedX_local hd S U N e A x y i j a h r]

lemma liftedX_solution {d : I → ℕ} {S U : Polynomial K} {N e : ℕ} {A : Fin (e-1) → BiPoly}
    (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    {x y : XCore I e D → K} (hx : OC (xDeg d e D) x)
    (h : plainPoly hd S x = xMatrix hd e A y) :
    x = liftedX hd S U N e A y := invS_solution hd hu he hx h

lemma xTwist_oc {d : I → ℕ} {e : ℕ} {x : XCore (I × ℕ) e D → K}
    (hx : OC (xDeg (lineDeg d) e D) x) (π : K) (M : ℕ) :
    OC (xDeg (lineDeg d) e D) (xTwist π hd e M x) := by
  have hy : OC (xDeg (lineDeg d) e D) (xPrev e M x) :=
    (hx.select (e := xDeg (lineDeg d) e D)
      (fun z => ((((z.1.1.1.1,z.1.1.1.2-1),z.1.1.2),z.1.2),z.2+M)) (M+1)
      (by intro z; simp only [xDeg,uvDeg,frontDeg,laurentDeg,lineDeg]; omega)).zero_if
        (fun z => z.1.1.1.2 = 0)
  exact (GermExpansion.oc_unshift (xPlain_oc hd (derivative D) hy)).const _


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms FullMoment.Connection FullMoment.Forms.Koszul
open FullMoment.Kummer HVar.TBlock
open scoped Classical
noncomputable section

lemma XRegular.regular {G : BiPoly} {c : ℕ} {he : 0 < G.natDegree}
    {ι : Type} [Fintype ι] {b : ι → Poly} {D : Polynomial K}
    (hb : Function.Injective b) (hG : G = biRoots (liftUni ∘ b))
    (h : XRegular he c) (hg : 1 < G.natDegree) (hs : CompatibleDen G D) :
    ∃ (S U : Polynomial K) (N : ℕ) (A : Fin (G.natDegree-1) → BiPoly),
      Bound U 1 ∧ Bound (D^N-S*U) (1/3) ∧ (∀ j i, Bound ((A j).coeff i) 1) ∧
      ∀ {I J : Type} {d : I → ℕ}
      {hd : Mono D} (hx : ExactX (lineDeg d) G he hd)
      {E : J → Module.End K (oc (stdDeg (lineDeg d) G.natDegree D))} {i t : J}
      (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
      {π : K} {M : ℕ}, (∀ x, (E t x).val = standardHDT π G he hd M x.val) →
      ∀ v : oc (xDeg (lineDeg d) G.natDegree D),
        (reducedOp E (hx.complement hF) t v).val =
          regularX hd S U N G.natDegree A v.val + xTwist π hd G.natDegree M v.val := by
  obtain ⟨S,n,_,hsep,hS,approximates⟩ := hs
  obtain ⟨U,_,hu,he'⟩ := approximates 1 1
  simp only [pow_one] at he'
  obtain ⟨A,ha,hA⟩ := XRegular.uniform_integral hb hG h hg hsep hS
  refine ⟨S,U,n*(1+1),A,hu,he',ha,?_⟩
  intro I J d hd hx E i t hF π M ht v
  have hv : OC (xDeg (lineDeg d) G.natDegree D) v.val := v.property
  let w := reducedOp E (hx.complement hF) t v
  let z := plainT hd v.val + xTwist π hd G.natDegree M v.val
  have hz : OC (xDeg (lineDeg d) G.natDegree D) z :=
    (GermExpansion.oc_deriv hd hv).add (xTwist_oc hd hv π M)
  have hw : OC (xDeg (lineDeg d) G.natDegree D) w.val := w.property
  have hl : w.val - z = liftedX hd S U (n*(1+1)) G.natDegree A v.val := by
    refine liftedX_solution hd hu he' (hw.sub hz) ?_
    change xPlain_map hd _ S (w.val-z) = _
    rw [map_sub]
    change plainPoly hd S w.val - plainPoly hd S z = _
    exact sub_eq_iff_eq_add.mpr ((hA hx hF ht v).trans (add_comm _ _))
  change w.val = _
  rw [regularX,← hl]
  unfold z
  abel

end
end FullMoment.Affine
