import Conjectures.Goldbach.Anon16Fermat5p7.Part119

namespace F57Half.COverlap
open Polynomial CLocalTwo
open LocalTwo (B up down upP upInj downKer)
noncomputable section

theorem dyadic_finite {x z : B} (he : z^2+125*z=x^7+5^6) (hn : x ≠ 5) :
    ∃ (k : ℕ) (u : B), 0 < k ∧ x = 5 + 2^k*u ∧ down u ≠ 0 := by
  have hh := congrArg down he
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat] at hh
  have hf : ∀ a b : ZMod 2, b^2+125*b=a^7+5^6 → a-5=0 := by decide
  have hdiv : 2 ∣ x-5 := downKer.mp (by rw [map_sub,map_ofNat]; exact hf _ _ hh)
  have hd : FiniteMultiplicity 2 (x-5) := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have hm : x-5 ∈ ⨅ k : ℕ, Ideal.span {(2:B)}^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    have hne : Ideal.span {(2:B)} ≠ ⊤ := by
      have hker : Ideal.span {(2:B)} = RingHom.ker down := by
        ext v
        rw [Ideal.mem_span_singleton,RingHom.mem_ker,downKer]
      rw [hker]
      exact RingHom.ker_ne_top down
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hne,Submodule.mem_bot] at hm
    exact hn (sub_eq_zero.mp hm)
  obtain ⟨u,hu,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 (x-5),u,?_,by linear_combination hu,mt downKer.mp ho⟩
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,pow_zero,one_mul] at hu
  exact ho (hu ▸ hdiv)

private theorem evalUp (p : B[X]) : (upP p).eval 5 = up (p.eval 5) := by
  have hh := eval_map_apply (p:=p) up (5:B)
  rw [map_ofNat] at hh
  exact hh

private theorem vanishP {t : Integral} (ht : t ∈ pointP.comap inc) :
    X-C 5 ∣ t.re+C 250*t.im := by
  change inc t ∈ Ideal.span { (⟨(X-C 5),0⟩ : Rational),
    (⟨-(C (625/2)),1⟩ : Rational)} at ht
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp ht
  have hp := congrArg (fun w : Rational => w.re.eval 5+(625/2)*w.im.eval 5) ha
  change (_:ℚ) = (upP t.re-CLocalTwo.shift*upP t.im).eval 5+(625/2)*(upP t.im).eval 5 at hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,CLocalTwo.shift,eval_add,eval_mul,eval_pow,eval_neg,
    eval_sub,eval_X,eval_zero,eval_one,eval_C,evalUp] at hp
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C]
  apply upInj
  rw [map_add,map_mul,map_ofNat,map_zero]
  linear_combination -hp

private theorem contractionP : pointP.comap inc ≤
    Ideal.span {affine (X-C 5), (⟨-C 250,1⟩ : Integral)} := by
  intro t ht
  obtain ⟨q,hq⟩ := vanishP ht
  refine Ideal.mem_span_pair.mpr ⟨affine q,affine t.im,?_⟩
  rw [mul_comm (affine q),←map_mul,←hq]
  apply QuadraticAlgebra.ext <;> simp [affine]; ring


theorem finite_lift {x z u : B} {k : ℕ} (he : z^2+125*z=x^7+5^6) (hz : down z=0)
    (hx : x = 5 + 2^k*u) :
    pointP.comap inc ≤ (finiteI x z).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
  have hu : x-5 = 2^k*u := by rw [hx,add_sub_cancel_left]
  obtain ⟨v,hv⟩ := finiteVertical he hz
  rw [hu,mul_assoc] at hv
  have hmem {a b c : B} (h : a-b = 2^k*c) :
      affine (C (a-b)) ∈ Ideal.span {(2:Integral)^k} := by
    rw [h,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine contractionP.trans (Ideal.span_le.mpr ?_)
  rintro t (rfl|ht)
  · refine Submodule.mem_sup.mpr ⟨_,finiteX x z,_,hmem hu,?_⟩
    rw [←map_add,map_sub]
    congr 1
    ring
  · rw [Set.mem_singleton_iff] at ht
    subst t
    refine Submodule.mem_sup.mpr ⟨_,finiteZ x z,_,hmem hv,?_⟩
    apply QuadraticAlgebra.ext <;> simp [affine]; ring

end
end F57Half.COverlap
