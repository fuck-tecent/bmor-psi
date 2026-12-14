import Mathlib
open Polynomial
namespace QuarticBound
variable {F : Type} [Field F]
noncomputable def mid (u v a h : F) : F[X] :=
  -1 - C (u*v-a/(u*v))*X^2 + C h*X^3 + C a*X^4
noncomputable def disc (u v : F) (B : F[X]) := B^2 - C (4*u*v)*X^2
noncomputable def res (u v r t : F) (B D : F[X]) :=
  (C v*D-C t*B)*(C u*D-C r*B)+C ((t*u-v*r)^2)*X^2
noncomputable def quad (u v z b : F) := C (v*z^2)*X^2+C b*X+C u


variable [IsAlgClosed F]
theorem simple (u v z : F) (B : F[X]) (h : (disc u v B).eval z ≠ 0) :
    (quad u v z (B.eval z)).Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=F) (K:=F)]
  intro x
  by_contra! he
  simp [quad,derivative_mul,derivative_pow] at he
  apply h
  simp [disc]
  linear_combination (2*(v*z^2)*x + B.eval z)*he.2 - 4*(v*z^2)*he.1

theorem cross (u v r t z : F) (B D : F[X]) (hu : u ≠ 0)
    (h : (res u v r t B D).eval z ≠ 0) :
    IsCoprime (quad u v z (B.eval z)) (quad r t z (D.eval z)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=F) (K:=F)]
  intro x
  by_contra! he
  simp [quad] at he
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hu] at he
  apply h
  simp [res]
  apply mul_left_cancel₀ hx
  rw [mul_zero]
  have h1 : (v*D.eval z-t*B.eval z)*x = t*u-v*r := by
    linear_combination v*he.2 - t*he.1
  have h2 : (u*D.eval z-r*B.eval z) = -(t*u-v*r)*z^2*x := by
    apply mul_left_cancel₀ hx
    linear_combination u*he.2 - r*he.1
  rw [h2]
  linear_combination -(t*u-v*r)*z^2*x*h1

theorem pair (u v a h z : F) (hu : u ≠ 0) (hh : h ≠ 0) (hz : z ≠ 0)
    (htwo : (2:F) ≠ 0) :
    IsCoprime (quad u v z ((mid u v a h).eval z)) (quad u v z ((mid u v a (-h)).eval z)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=F) (K:=F)]
  intro x
  by_contra! he
  simp [quad,mid] at he
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hu] at he
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hh) (pow_ne_zero 3 hz)) hx
  linear_combination he.1 - he.2

noncomputable def raw (u v a s : F) :=
  C (4*(a/(u*v))*a/s)*X^2 -
    (C v*X^2 - C (s+u*v-a/(u*v)-a/s)*X + C (u*s))^2
theorem split (u v a h z s : F) (hs : s ≠ 0) (hz : z^2 = s⁻¹)
    (hh : h^2 = 4*(a/(u*v))*a) :
    C (-(z^4))*raw u v a s =
      quad u v z ((mid u v a h).eval z) * quad u v z ((mid u v a (-h)).eval z) := by
  have hw : z^2*s=1 := by rw [hz,inv_mul_cancel₀ hs]
  have hb : z^2*(s+u*v-a/(u*v)-a/s) =
      1+(u*v-a/(u*v))*z^2-a*z^4 := by
    rw [div_eq_mul_inv a s,← hz]
    linear_combination hw
  have hc : z^2*(u*s)=u := by linear_combination u*hw
  have hd : z^4*(4*(a/(u*v))*a/s) = h^2*z^6 := by
    rw [div_eq_mul_inv,← hz,hh]
    ring
  have hbase : C (z^2)*(C v*X^2 - C (s+u*v-a/(u*v)-a/s)*X + C (u*s)) =
      C (v*z^2)*X^2 - C (1+(u*v-a/(u*v))*z^2-a*z^4)*X + C u := by
    rw [← hb]; conv_rhs => rhs; rw [← hc]
    simp only [map_mul,map_pow]
    ring
  unfold raw
  have he := congrArg (C : F →+* F[X]) hd
  simp only [map_mul,map_pow] at he
  simp only [mid,quad,eval_add,eval_sub,eval_neg,eval_one,eval_mul,eval_C,eval_pow,eval_X]
  simp only [map_mul,map_pow,map_neg,map_add,map_sub,map_one] at hbase ⊢
  have TT := congrArg (fun x : F[X] => x^2) hbase
  linear_combination -X^2*he + TT
noncomputable def fence (u v r t a h k : F) :=
  (disc u v (mid u v a h)) *
  (disc u v (mid u v a (-h))) *
  (disc r t (mid r t a k)) *
  (disc r t (mid r t a (-k))) *
  (res u v r t (mid u v a h) (mid r t a k)) *
  (res u v r t (mid u v a h) (mid r t a (-k))) *
  (res u v r t (mid u v a (-h)) (mid r t a k)) *
  (res u v r t (mid u v a (-h)) (mid r t a (-k)))

theorem nz (u v r t a h k : F) (hu : u ≠ r) (hv : v ≠ t) :
    fence u v r t a h k ≠ 0 := by
  intro he
  have hh := congrArg (eval (0:F)) he
  simp [fence,disc,res,mid,sub_ne_zero.mpr hu.symm,sub_ne_zero.mpr hv.symm,
    sub_ne_zero.mpr hu,sub_ne_zero.mpr hv] at hh
  grind

theorem bd (u v r t a h k : F) :
    (fence u v r t a h k).natDegree ≤ 64 := by
  unfold fence disc res mid
  compute_degree!
theorem combine (u v r t a h k z s : F) (hu : u ≠ 0) (hr : r ≠ 0)
    (hh : h^2 = 4*(a/(u*v))*a) (hk : k^2 = 4*(a/(r*t))*a)
    (hh0 : h ≠ 0) (hk0 : k ≠ 0) (htwo : (2:F) ≠ 0)
    (hs : s ≠ 0) (hz : z^2 = s⁻¹)
    (hg : (fence u v r t a h k).eval z ≠ 0) :
    (raw u v a s * raw r t a s).Separable := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz; exact hs hz.symm
  simp only [fence, eval_mul, ne_eq, mul_eq_zero, not_or] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨d₁,d₂⟩,d₃⟩,d₄⟩,e₁⟩,e₂⟩,e₃⟩,e₄⟩ := hg
  have h1 := (simple u v z (mid u v a h) d₁).mul
    (simple u v z (mid u v a (-h)) d₂) (pair u v a h z hu hh0 hz0 htwo)
  have h2 := (simple r t z (mid r t a k) d₃).mul
    (simple r t z (mid r t a (-k)) d₄) (pair r t a k z hr hk0 hz0 htwo)
  have hf := h1.mul h2 (IsCoprime.mul_left
    (IsCoprime.mul_right (cross u v r t z (mid u v a h) (mid r t a k) hu e₁)
      (cross u v r t z (mid u v a h) (mid r t a (-k)) hu e₂))
    (IsCoprime.mul_right (cross u v r t z (mid u v a (-h)) (mid r t a k) hu e₃)
      (cross u v r t z (mid u v a (-h)) (mid r t a (-k)) hu e₄)))
  rw [← split u v a h z s hs hz hh, ← split r t a k z s hs hz hk, mul_mul_mul_comm] at hf
  exact hf.of_mul_right
end QuarticBound
open QuarticBound



theorem Conjectures.QuadraticPrimes.FiE1QuarticExceptions : (∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime], 2 < p →
∀ (K : Type) [Field K] [Algebra (ZMod p) K],
let Q := fun (u v a s : K) =>
  let b := a / (u*v)
  Polynomial.C (4*b*a/s) * Polynomial.X^2 -
    (Polynomial.C v * Polynomial.X^2 - Polynomial.C (s+u*v-b-a/s) * Polynomial.X + Polynomial.C (u*s))^2
∀ a u v r t : K, a ≠ 0 → u*v ≠ 0 → r*t ≠ 0 → u ≠ r → v ≠ t →
  ∃ bad : Finset (ZMod p), bad.card ≤ M ∧ ∀ s : ZMod p, s ≠ 0 → s ∉ bad →
    Squarefree (Q u v a (algebraMap (ZMod p) K s) * Q r t a (algebraMap (ZMod p) K s))) := by
  classical
  refine ⟨64, ?_⟩
  intro p fp hp K inst alg Q a u v r t ha huv hrt hur hvt
  let F := AlgebraicClosure K
  let j := algebraMap K F
  let g := j.comp (algebraMap (ZMod p) K)
  have htwo : (2:F) ≠ 0 := by
    have hi : (2:ZMod p) ≠ 0 := by
      have hv : ((2:ℕ):ZMod p).val = 2 := ZMod.val_natCast_of_lt hp
      norm_num at hv
      intro he
      simp [he] at hv
    have ht := (map_ne_zero_iff g g.injective).mpr hi
    have hg2 : g 2 = 2 := by simpa only [Nat.cast_ofNat] using map_natCast g 2
    rw [hg2] at ht
    exact ht
  have hf : (4:F) ≠ 0 := by
    rw [show (4:F) = 2^2 by ring]
    exact pow_ne_zero 2 htwo
  have hA := (map_ne_zero_iff j j.injective).mpr ha
  have hU := (map_ne_zero_iff j j.injective).mpr huv
  have hR := (map_ne_zero_iff j j.injective).mpr hrt
  rw [map_mul] at hU hR
  obtain ⟨h,hh⟩ := IsAlgClosed.exists_pow_nat_eq (4*(j a/(j u*j v))*j a) (by decide : 0 < 2)
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (4*(j a/(j r*j t))*j a) (by decide : 0 < 2)
  have hh0 : h ≠ 0 := by
    intro he
    exact mul_ne_zero (mul_ne_zero hf (div_ne_zero hA hU)) hA (by rw [← hh, he];ring)
  have hk0 : k ≠ 0 := by
    intro he
    exact mul_ne_zero (mul_ne_zero hf (div_ne_zero hA hR)) hA (by rw [← hk, he];ring)
  choose z hz using fun s : ZMod p => IsAlgClosed.exists_pow_nat_eq (g s)⁻¹ (by decide : 0 < 2)
  have zi : Function.Injective z := by
    intro s t' hst
    have he := hz s
    rw [hst,hz] at he
    exact g.injective (inv_injective he.symm)
  let P := fence (j u) (j v) (j r) (j t) (j a) h k
  have hP : P ≠ 0 := nz _ _ _ _ _ _ _ (j.injective.ne hur) (j.injective.ne hvt)
  let bad := Finset.univ.filter fun s => z s ∈ P.roots.toFinset
  refine ⟨bad, ?_, ?_⟩
  · exact (Finset.card_le_card_of_injOn (s:=bad) (t:=P.roots.toFinset) z
      (fun s hs => (Finset.mem_filter.mp hs).2) zi.injOn).trans
        (P.roots.toFinset_card_le.trans (P.card_roots'.trans (bd _ _ _ _ _ _ _)))
  intro s hs hb
  have hg : P.eval (z s) ≠ 0 := by
    intro he
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP).mpr he)⟩)
  apply Polynomial.Separable.squarefree
  apply (Polynomial.separable_map j).mp
  have hm : ∀ i l : K, (Q i l a (algebraMap (ZMod p) K s)).map j =
      raw (j i) (j l) (j a) (g s) := by
    intro i l
    have hj4 : j 4 = 4 := by simpa only [Nat.cast_ofNat] using map_natCast j 4
    simp [Q,raw,g,hj4]
  rw [Polynomial.map_mul,hm,hm]
  exact combine _ _ _ _ _ _ _ _ _ (left_ne_zero_of_mul hU) (left_ne_zero_of_mul hR)
    hh hk hh0 hk0 htwo ((map_ne_zero_iff g g.injective).mpr hs) (hz s) hg
