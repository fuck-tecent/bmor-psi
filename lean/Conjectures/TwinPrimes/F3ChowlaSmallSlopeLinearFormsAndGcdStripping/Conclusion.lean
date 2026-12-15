import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.Heights
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.Pools
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.Normalization

/- SixCancellation.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

theorem phase_ne {P B H : R3} (hi : Irreducible P) (hb : IsCoprime P B)
    (hh : IsCoprime P H) : crtPhaseBase B H P ≠ 0 := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hn (x : R3) (hx : IsCoprime P x) : AdjoinRoot.mk P x ≠ 0 :=
    fun hz => hi.coprime_iff_not_dvd.mp hx (AdjoinRoot.mk_eq_zero.mp hz)
  rw [crtPhaseBase,dite_eq_left hi]
  exact div_ne_zero (neg_ne_zero.mpr (hn _ hh))
    (mul_ne_zero (hn _ hb) (pow_ne_zero _ (hn _ (PerfectField.separable_of_irreducible hi))))

variable {n d e r k : ℕ}

namespace Scene
variable (s : Scene n d e r k)

theorem check_pair (t : BandSplit r (wideA n d e r) (wideV d e r))
    (hi : Irreducible s.p) (hp : IsCoprime s.p (s.M*s.L*(s.M*s.b-s.L*s.a)))
    {z : MonicPair3} (hz : z ∈ poolRows t s.M s.L (s.M*s.b-s.L*s.a) s.p) :
    s.okPair z.1.val z.2.val ∧ s.okRight z.2.val := by
  have hd : s.q.natDegree ≤ 6*(r/1000) := by rw [← s.hk]; exact s.dq
  have hq := resSmall_irreducible s.hq.ne_zero hi (by have := s.dp; have := s.hr; omega)
  obtain ⟨hc,hm,hu,hw,_⟩ := poolBasis t s.hr hi s.dp s.hq.ne_zero hd hz
  obtain ⟨V,hv,hV⟩ := poolBasisY t hz
  have hdeg := (poolBand_spec (t.gap.trans t.sep) (poolPairs_mem.mp hz).2).2.1
  refine ⟨⟨hc,hm.of_mul_right_left,hm.of_mul_left_right.of_mul_right_right,hu,
      (hp.of_mul_right_left.of_mul_right_left.mul_right hq.pow_right).symm⟩,
    z.2.property,hdeg.trans t.right.symm,hu.of_mul_left_right.of_mul_right_left.symm,
    V,hv,?_⟩
  intro P hP
  have hdiv : P ∣ z.2.val := by rw [hv]; exact dvd_prod_of_mem _ hP
  have h₁ := hm.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  have h₂ := hu.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  have h₃ := hw.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  obtain ⟨hmP,hiP,hlo⟩ := hV P hP
  refine ⟨hmP,hiP,hlo,(h₂.of_mul_right_left.mul_right
    (h₁.of_mul_right_left.mul_right h₂.of_mul_right_right.pow_right)).pow_right,
    phase_ne hiP ?_ h₃⟩
  exact ((h₂.of_mul_right_right.pow_right.mul_right h₂.of_mul_right_left.pow_right).mul_right
    h₁.of_mul_right_right.pow_right).mul_right h₁.of_mul_right_left.pow_right

theorem axis (t : BandSplit r (wideA n d e r) (wideV d e r))
    (hi : Irreducible s.p) (hp : IsCoprime s.p (s.M*s.L*(s.M*s.b-s.L*s.a))) :
    ‖∑ z ∈ poolRows t s.M s.L (s.M*s.b-s.L*s.a) s.p,
        dualRemainder s.p s.M s.L s.a s.b z s.χ‖*3^(2*r) ≤
      ((wideA n d e r+2:ℕ):ℝ) * (((wideV d e r+1:ℕ):ℝ)*(3:ℝ)^(poolDegree n d e r+1)) := by
  let H := poolExclude s.M s.L (s.M*s.b-s.L*s.a) s.p
  let S := poolBand t.j₁ t.q₁ t.t₁ H
  let T := poolBand t.j₂ t.q₂ t.t₂ H
  let F := fun Z Y => dualRemainder s.p s.M s.L s.a s.b (asMonic Z,asMonic Y) s.χ
  obtain ⟨_,hlt,hgap,hsep,_⟩ := t.ordered
  have hS (Z : R3) (hz : Z ∈ S) :
      Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z) := by
    obtain ⟨hm,hd,hs,_⟩ := poolBand_spec (hlt.trans hgap) hz
    exact ⟨hm,hd.trans t.left.symm,PerfectField.separable_iff_squarefree.mpr hs⟩
  have hT (Y : R3) (hy : Y ∈ T) : Y.Monic := (poolBand_spec (hgap.trans hsep) hy).1
  have hm (Z : R3) (hz : Z ∈ S) (Y : R3) (hy : Y ∈ T) :
      s.okPair Z Y ∧ s.okRight Y :=
    s.check_pair t hi hp (z := (⟨Z,(hS _ hz).1⟩,⟨Y,hT _ hy⟩)) (poolPairs_mem.mpr ⟨hz,hy⟩)
  have hsum : (∑ z ∈ poolPairs S T, dualRemainder s.p s.M s.L s.a s.b z s.χ) =
      ∑ Z ∈ S, ∑ Y ∈ T, F Z Y := by
    rw [← poolPairs_sum (fun Z hz => (hS Z hz).1) hT F]
    apply sum_congr rfl
    intro z _
    dsimp only [F]
    rw [asMonic_of_monic z.1.property,asMonic_of_monic z.2.property]
  unfold poolRows
  rw [hsum]
  rcases S.eq_empty_or_nonempty with he|⟨Z,hz⟩
  · rw [he,sum_empty,norm_zero,zero_mul]
    positivity
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
    (s.estimate hS (T := T) (fun Y hy => (hm Z hz Y hy).2)
      (fun x hx y hy => (hm x hx y hy).1))

end Scene
end
end Chowla06.Dual

/- SixJoint.lean -/
/- The pool construction and normalization follow the proofs in Chowla02,
   PoolAxis.lean and PoolActual.lean. The first slope here is monic. -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e r k l : ℕ} {M L a b h : R3} {S : Finset R3}

theorem price (H : Window n d e r) (hr : 100 ≤ r) (hb : 100*(n+1)*n ≤ 3^(r/10)) :
    ((Window.wideA n d e r+2:ℕ):ℝ) * ((Window.wideV d e r+1:ℕ):ℝ)*3 ≤ (3:ℝ)^r := by
  have hw : Window.wideA n d e r + Window.wideV d e r ≤ n := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have := H.budget
    unfold Window.s Window.m Window.Δ
    omega
  have hn : 1 ≤ n := by have := H.budget; omega
  have h₁ : (Window.wideA n d e r+2)*(Window.wideV d e r+1)*3 ≤ 3^r := by
    calc
      _ ≤ (n+2)*(n+1)*3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ 100*(n+1)*n := by nlinarith
      _ ≤ _ := hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast h₁

theorem cancel (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hbudget : 100*(n+1)*n ≤ 3^(r/10))
    (hm : M.natDegree = e) (hM : M.Monic) (hL : L ≠ 0)
    (ha : a.natDegree ≤ n-d-e+M.natDegree) (hab : M*b-L*a=h)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    PoolCancellation n d e r M L a b (poolAxes r M L h) (poolRows s M L h) := by
  subst h
  rintro χ ⟨q,hq,hd,hv⟩
  have hn : ∃ Q : R3, Q.Monic ∧ Q.natDegree ≤ 6*(r/1000) ∧ ∀ x : V3 (n-d-e),
      (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧ x.val = Q*v) →
      χ x = 1 := by
    rcases monic_or_neg hq with h|h
    · exact ⟨q,h,hd,hv⟩
    refine ⟨-q,h,by simpa only [natDegree_neg] using hd,?_⟩
    rintro x ⟨v,hv',hx⟩
    exact hv x ⟨-v,by simpa only [degree_neg] using hv',by rw [hx]; ring⟩
  obtain ⟨Q,hQ,hQd,hc⟩ := hn
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := M*b-L*a) (.inl ⟨hM,monic_or_neg hL⟩)
  apply le_of_mul_le_mul_right _ (show 0 < (3:ℝ)^r by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ ((3:ℝ)^poolDegree n d e r) ?_) ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    let D : Scene n d e r (r/1000) :=
      ⟨H,he,hr,rfl,hs,M,L,p,Q,a,b,χ,hM,hmon p hp,hQ,hm,hpr,hQd,ha,hc⟩
    have ht := D.axis s hir (hir.coprime_iff_not_dvd.mpr hph)
    apply le_of_mul_le_mul_right _ (show 0 < (3:ℝ)^r by positivity)
    rw [mul_assoc, ← pow_add, ← two_mul]
    refine ht.trans ?_
    rw [pow_succ,show ∀ x y z : ℝ, x*(y*(z*3))=z*(x*y*3) from by intros; ring]
    exact mul_le_mul_of_nonneg_left (price H hr hbudget) (by positivity)
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

theorem joint (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hk : 2*n+2*r ≤ k*(r/2)) (hl : 0 < l)
    (hlen : 2*n+2*r ≤ l*(r/10))
    (hcost : 2^l*(poolPrice n)^(l+1) ≤ 3^(n/mainDen k l))
    (hbudget : 100*(n+1)*n ≤ 3^(n/mainDen k l))
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hm : M.natDegree = e) (hd : L.natDegree = d)
    (hM : M.Monic) (hL : L ≠ 0) (hh : h ≠ 0) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) :
    JointData n d e r (n/mainDen k l) M L a b h S := by
  have hsmall := (mainGain H hk hl rfl).2
  have hb := hbudget.trans (Nat.pow_le_pow_right (by decide)
    (show n/mainDen k l ≤ r/10 by omega))
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hh' : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le hm.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hd.le (hf x hx).2.1.le).trans (by omega)
  have ha : a.natDegree ≤ n-d-e+M.natDegree := by
    have hx' : x.natDegree = n-d-e := natDegree_X_pow _
    have := H.degree_lt
    rw [show a = M*x+a-M*x by ring]
    exact (natDegree_sub_le _ _).trans (max_le ((hf x hx).2.1.le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  let s := H.wideSplit hr
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) (.inl ⟨hM,monic_or_neg hL⟩)
  exact poolControl H hm hd hM.ne_zero hL hab hf hi hmon hcard
    (poolFamily s hr _ M L h) (fun _ _ _ hz => (poolRows_support s hz).2)
    (poolSize H hr hlen hb hcost hM.ne_zero hL hh hm hd hh' s)
    (cancel H he hr hs hb hm hM hL ha hab s)

end
end Chowla06.Dual

/- SixOrdered.lean -/
/- For small slopes a single fixed margin suffices.  The conversion of
axis estimates to normalized sums uses the argument in Chowla02,
JointSupply.lean and Assembly.lean, with sign and order handled separately. -/
namespace Chowla06
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def Ordered (δ K : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ μ : R → ℤ, Mob μ → ∀ a b c d : R,
    Row N a b → Row N c d → a.Monic → a.natDegree ≤ c.natDegree →
    a*d-c*b ≠ 0 → IsCoprime (c*a) (a*d-c*b) →
    (a.natDegree : ℝ) ≤ 1/100*N → (c.natDegree : ℝ) ≤ 1/100*N →
    Bound (box N) (pair μ a b c d) (scale N δ K)

theorem half_window {d e N : ℕ} (hd : (d:ℝ) ≤ 1/100*N) (he : (e:ℝ) ≤ 1/100*N) :
    19*((d:ℝ)+e)+6*min (d:ℝ) (e:ℝ) ≤ (1-1/2)*((N+d+e:ℕ):ℝ) := by
  push_cast
  linarith [min_le_left (d:ℝ) e, Nat.cast_nonneg (α:=ℝ) N,
    Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) e]

theorem ordered_decay : ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ Ordered δ K := by
  have hη : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨k,l,n₁,_,hl,hScale⟩ := axisScale hη
  obtain ⟨n₂,hCost⟩ := mainCost k l
  obtain ⟨n₃,hGrowth⟩ := poolGrowth k l
  obtain ⟨n₄,hAxis⟩ := Window.choose_axis hη
  have hq := mainDen_pos k l
  let δ := (mainDen k l:ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let B := n₁+n₂+n₃+n₄+mainDen k l
  let K := 3+3+(3:ℝ)^(δ*(B:ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,K,hδ,hK,?_⟩
  intro N _ μ hμ a b c d ha hc hm hle hd hcop he hf ψ hψ
  let n := N+c.natDegree+a.natDegree
  have hlen : n-c.natDegree-a.natDegree = N := by unfold n; omega
  have hS : ∀ x, x ∈ monics N ↔ Monic x ∧ x.natDegree = n-c.natDegree-a.natDegree := by
    rw [hlen]
    exact monics_spec N
  let A := b-a*X^N
  let D := d-c*X^N
  have eq : a*D-c*A = a*d-c*b := by unfold A D; ring
  have hbox (x : R) (hx : x ∈ monics N) :
      (a*x+A).Monic ∧ (a*x+A).natDegree = n-c.natDegree ∧
      (c*x+D).Monic ∧ (c*x+D).natDegree = n-a.natDegree := by
    have hu := center_mem.mpr ((monics_spec N x).mp hx)
    rw [show a*x+A = a*(x-X^N)+b by unfold A; ring,
      show c*x+D = c*(x-X^N)+d by unfold D; ring]
    obtain ⟨h₁,h₂⟩ := ha.value hu
    obtain ⟨h₃,h₄⟩ := hc.value hu
    exact ⟨h₁,by unfold n; omega,h₃,by unfold n; omega⟩
  have hw : ‖((3:ℂ)^(n-c.natDegree-a.natDegree))⁻¹ *
      ∑ x ∈ monics N, twist (n-c.natDegree-a.natDegree) μ a c A D ψ x‖ ≤
      K*(3:ℝ)^(-(δ*(n:ℝ))) := by
    by_cases hn : B ≤ n
    · unfold B at hn
      obtain ⟨r,_,_,hrη,_,hw⟩ := hAxis n (by omega)
      have H := hw c.natDegree a.natDegree (half_window hf he)
      obtain ⟨hr₀,hrn,hk,hml,hL⟩ := hScale (by omega) H hrη
      obtain ⟨h₁,h₂⟩ := hCost n (by omega)
      obtain ⟨h₃,h₄⟩ := hGrowth n (by omega)
      have hpos : 1 ≤ n/mainDen k l := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hj := Dual.joint H hle hr₀ hrn hk hl hL h₃ h₄ hS rfl rfl hm hc.1 hd eq hbox
      have hp : IsCoprime (a*c) (a*d-c*b) := by rw [mul_comm]; exact hcop
      have hx := mainEstimate H hr₀ hS hμ hψ.1 hψ.2.1 hψ.2.2 rfl rfl
        eq hp hbox hk hl hml h₁ h₂ hpos hj
      refine (twist_of_axes hS hμ hψ.2.1 hψ.2.2 (by positivity) hx).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · refine (trivial_twist_bound (M := a) (L := c) (a := A) (b := D) hS hμ hψ.2.2).trans ?_
      have hnk : (n : ℝ) ≤ B := Nat.cast_le.mpr (le_of_not_ge hn)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_mul_inv]
      apply (one_le_div (by positivity)).mpr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (mul_le_mul_of_nonneg_left hnk hδ.le)).trans (le_add_of_nonneg_left (by positivity))
  unfold twist A D at hw
  rw [hlen,(monics_spec N).recenter,add_sub_cancel,add_sub_cancel] at hw
  apply (normalized_iff N δ K _).mp
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold n; omega)) hδ.le))

end
end Chowla06

/- SixFinal.lean -/
namespace Chowla06
open Polynomial

theorem Ordered.signed {δ K : ℝ} (H : Ordered δ K)
    {N : ℕ} {μ : R → ℤ} {a b c d : R}
    (hN : 1 ≤ N) (hμ : Mob μ) (ha : Row N a b) (hc : Row N c d)
    (hle : a.natDegree ≤ c.natDegree)
    (hd : a*d-c*b ≠ 0) (hp : IsCoprime (c*a) (a*d-c*b))
    (he : (a.natDegree : ℝ) ≤ 1/100*N) (hf : (c.natDegree : ℝ) ≤ 1/100*N) :
    Bound (box N) (pair μ a b c d) (scale N δ K) := by
  rcases monic_or_neg ha.1 with hm | hm
  · exact H N hN μ hμ a b c d ha hc hm hle hd hp he hf
  have ht : -a*d- -c*b = -(a*d-c*b) := by ring
  apply Bound.reflect
  exact H N hN μ hμ (-a) b (-c) d ha.neg hc.neg hm
    (by rwa [natDegree_neg,natDegree_neg]) (by rw [ht]; exact neg_ne_zero.mpr hd)
    (by rw [ht,neg_mul_neg]; exact hp.neg_right)
    (by rwa [natDegree_neg]) (by rwa [natDegree_neg])

theorem Ordered.core {δ K : ℝ} (H : Ordered δ K) : Core (1/100) δ K := by
  intro N hN μ hμ a b c d ha hc _ _ _ _ hd hp he hf
  rcases le_total a.natDegree c.natDegree with h|h
  · exact H.signed hN hμ ha hc h hd hp he hf
  have eq : pair μ a b c d = pair μ c d a b := by
    funext x
    exact mul_comm _ _
  rw [eq]
  exact H.signed hN hμ hc ha h
    (by rw [← neg_sub]; exact neg_ne_zero.mpr hd)
    (by rw [← neg_sub,mul_comm a c]; exact hp.neg_right) hf he

theorem primitive_decay : PrimitiveDecay := by
  obtain ⟨δ,K,hδ,hK,h⟩ := ordered_decay
  exact ⟨1/100,δ,K,by norm_num,hδ,hK,h.core⟩

theorem uniform_decay : UniformDecay := primitive_to_uniform primitive_decay

theorem task06 : Task06 := task06_iff.mpr uniform_decay

end Chowla06
