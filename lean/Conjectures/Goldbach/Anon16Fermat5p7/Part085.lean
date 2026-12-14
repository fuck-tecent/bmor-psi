import Conjectures.Goldbach.Anon16Fermat5p7.Part061

section
noncomputable section
namespace F57Half.Ideals
open Polynomial
variable {f u v r : ℚ[X]} {a b : ℚ}



theorem attach_linear (hp : u ∣ f - v^2) (hpt : f.eval a = b^2) (hb : b ≠ 0) :
    ∃ r : ℚ[X], u ∣ r-v ∧ ((u*(X-C a)) ∣ f-r^2) ∧
      (r.eval a=b ∨ r.eval a= -b) := by
  obtain ⟨g,hg⟩ := hp
  have he := congrArg (eval a) hg
  rw [eval_sub,eval_pow,hpt,eval_mul] at he
  suffices ∃ k : ℚ, g.eval a - 2*v.eval a*k-u.eval a*k^2=0 ∧
      (v.eval a+u.eval a*k=b ∨ v.eval a+u.eval a*k= -b) by
    obtain ⟨k,hk,hs⟩ := this
    refine ⟨v+u*C k,⟨C k,by ring⟩,?_,by simpa only [eval_add,eval_mul,eval_C] using hs⟩
    have hd : X-C a ∣ g - C 2*v*C k-u*(C k)^2 := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_sub,eval_mul,eval_mul,eval_mul,eval_pow,
        eval_C,eval_C]
      exact hk
    rw [show f-(v+u*C k)^2=u*(g-C 2*v*C k-u*(C k)^2) by
      rw [map_ofNat];linear_combination hg]
    exact mul_dvd_mul_left _ hd
  by_cases hx : u.eval a=0
  · rw [hx,zero_mul,sub_eq_zero] at he
    have hv : v.eval a ≠ 0 := by
      intro h
      exact pow_ne_zero 2 hb (by rw [he,h];norm_num)
    refine ⟨g.eval a/(2*v.eval a),?_,?_⟩
    · rw [hx,zero_mul,sub_zero,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hv),sub_self]
    · rw [hx,zero_mul,add_zero]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp he.symm
  · refine ⟨(b-v.eval a)/u.eval a,?_,Or.inl ?_⟩
    · field_simp
      linear_combination -he
    · rw [mul_div_cancel₀ _ hx];ring

theorem product_same_ordinate {p : ℚ[X]}
    (hp : u*p ∣ f-r^2) (hc : IsCoprime p (2*r)) :
    pairIdeal f u r * pairIdeal f p r = pairIdeal f (u*p) r := by
  obtain ⟨g,hg⟩ := hp
  let φ := embed f
  let l := sectionY f r
  have hl : φ u * φ p * φ g = l*(l+φ (2*r)) := by
    rw [← map_mul,← map_mul,←hg]
    change (⟨f-r^2,0⟩ : Curve f) = (⟨-r,1⟩ : Curve f) * (⟨-r,1⟩ + ⟨2*r,0⟩ : Curve f)
    apply QuadraticAlgebra.ext
    · change f-r^2 = -r*(-r+2*r)+f*1*(1+0)
      ring
    · change 0 = (-r)*(1+0)+1*(-r+2*r)+0*1*(1+0)
      ring
  unfold pairIdeal
  rw [Ideal.span_pair_mul_span_pair,map_mul]
  let P := Ideal.span {φ u*φ p,φ u*l,l*φ p,l*l}
  let J := Ideal.span {φ u*φ p,l}
  change P=J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    have h1 : φ u*φ p ∈ J := Ideal.subset_span (by simp)
    have h2 : l ∈ J := Ideal.subset_span (by simp)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact h1
    · exact J.mul_mem_left _ h2
    · exact J.mul_mem_right _ h2
    · exact J.mul_mem_left _ h2
  · have h1 : φ u*φ p ∈ P := Ideal.subset_span (by simp)
    have h2 : l*φ p ∈ P := Ideal.subset_span (by simp)
    have h3 : l*l ∈ P := Ideal.subset_span (by simp)
    have h4 : l*φ (2*r) ∈ P := by
      rw [show l*φ (2*r) = φ u*φ p*φ g - l*l by rw [hl];ring]
      exact P.sub_mem (P.mul_mem_right _ h1) h3
    have hl' : l ∈ P := by
      obtain ⟨c,d,he⟩ := hc.map φ
      rw [show l=c*(l*φ p)+d*(l*φ (2*r)) by linear_combination -l*he]
      exact P.add_mem (P.mul_mem_left _ h2) (P.mul_mem_left _ h4)
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact h1
    · exact hl'

theorem point_attach (hp : u ∣ f-v^2) (ha : f.eval a = b^2) (hb : b ≠ 0) :
    ∃ r : ℚ[X], u*(X-C a) ∣ f-r^2 ∧
      (pairIdeal f u v * pointIdeal f a b = pairIdeal f (u*(X-C a)) r ∨
       pairIdeal f u v * pointIdeal f a (-b) = pairIdeal f (u*(X-C a)) r) := by
  obtain ⟨r,hv,hd,hs⟩ := attach_linear hp ha hb
  have hv0 : eval a r ≠ 0 := by rcases hs with h|h <;> simp [h,hb]
  have hc : IsCoprime (X-C a) (2*r) := by
    apply (irreducible_X_sub_C a).prime.coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot,IsRoot.def,eval_mul,eval_ofNat]
    exact mul_ne_zero (by norm_num) hv0
  have he : pairIdeal f u v * pointIdeal f a (eval a r) = pairIdeal f (u*(X-C a)) r := by
    rw [←pairCongr f hv]
    change pairIdeal f u r * pairIdeal f (X-C a) (C (eval a r)) = _
    rw [←pairCongr f X_sub_C_dvd_sub_C_eval]
    exact product_same_ordinate hd hc
  exact ⟨r,hd,hs.imp (fun h => by rwa [←h]) (fun h => by rwa [←h])⟩

theorem conjugate_point (f : ℚ[X]) (a b : ℚ) :
    Ideal.map (conjugate f) (pointIdeal f a b) = pointIdeal f a (-b) := by
  have h1 : conjugate f (embed f (X-C a)) = embed f (X-C a) := (conjugate f).commutes _
  have h2 : conjugate f (linear f b) = -linear f (-b) := by
    change star (⟨-C b,1⟩ : Curve f) = -(⟨-C (-b),1⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    ext <;> simp
  unfold pointIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h1,h2,
    Set.pair_comm,Ideal.span_insert_neg,Set.pair_comm]

end F57Half.Ideals
end
end

section
noncomputable section
namespace F57Half.Ideals
open Polynomial
variable {f u v : ℚ[X]} {a b : ℚ}

theorem halve_reverse (hd : f.natDegree=7) {I G P : Ideal (Curve f)} {s : Curve f}
    (hs : s ≠ 0) (h : I*G=Ideal.span {s}) (hg : HasHalf (G*P)) :
    HasHalf (I*P) := by
  obtain ⟨J,z,hz,he⟩ := hg
  refine ⟨G*J,s*z,curveMulNe hd hs hz,?_⟩
  rw [←Ideal.span_singleton_mul_span_singleton,← h,← he]
  ring

theorem halve_reverse_plain (hd : f.natDegree=7) {I G : Ideal (Curve f)} {s : Curve f}
    (hs : s ≠ 0) (h : I*G=Ideal.span {s}) (hg : HasHalf G) :
    HasHalf I := by
  simpa only [Ideal.mul_top] using halve_reverse (P:=⊤) hd hs h
    (by rw [Ideal.mul_top];exact hg)

theorem mod_ordinate (f u v : ℚ[X]) (hu : u.natDegree ≠ 0) (hp : u ∣ f-v^2) :
    ∃ r : ℚ[X], r.natDegree < u.natDegree ∧ u ∣ f-r^2 ∧ pairIdeal f u v = pairIdeal f u r := by
  let r := v % u
  have hr : u ∣ v-r := by
    unfold r
    rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  refine ⟨r,natDegree_mod_lt v hu,?_,pairCongr f hr⟩
  rw [show f-r^2=(f-v^2)+(v-r)*(v+r) by ring]
  exact dvd_add hp (dvd_mul_of_dvd_left hr _)

theorem complement_square {g r : ℚ[X]} (hf : f.Monic) (hd : f.natDegree=7)
    (hir : Irreducible f) (hu : u.Monic) (h4 : u.natDegree = 4)
    (h3 : g.natDegree=3) (he : f-r^2=u*g)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    IsSquare (AdjoinRoot.mk f ((-1)^g.natDegree*g)) := by
  let _ : Fact (Irreducible f) := ⟨hir⟩
  rw [h4,show (-1:ℚ[X])^4=1 by ring,one_mul] at hsq
  rw [h3,show (-1:ℚ[X])^3 = -1 by ring,neg_one_mul,map_neg]
  have hn : AdjoinRoot.mk f u ≠ 0 := by
    rw [Ne,AdjoinRoot.mk_eq_zero]
    exact hf.not_dvd_of_natDegree_lt hu.ne_zero (by omega)
  obtain ⟨z,hz⟩ := isSquare_iff_exists_sq _ |>.mp hsq
  have hs := congrArg (AdjoinRoot.mk f) he
  rw [map_sub,map_pow,AdjoinRoot.mk_self,zero_sub,map_mul] at hs
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨AdjoinRoot.mk f r/z,?_⟩
  rw [div_pow,←hz]
  apply (eq_div_iff hn).mpr
  linear_combination hs

theorem halve_four (hf : f.Monic) (hd : f.natDegree=7) (hir : Irreducible f)
    (hu : u.Monic) (lo : 1 ≤ u.natDegree) (hi : u.natDegree ≤ 4) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    HasHalf (pairIdeal f u v) := by
  have hsep : IsCoprime f (derivative f) := hir.separable
  by_cases h3 : u.natDegree ≤ 3
  · have hc := hir.prime.coprime_iff_not_dvd.mpr (hf.not_dvd_of_natDegree_lt hu.ne_zero (by omega))
    exact halveSmall hf hd hsep hu lo h3 hc hp hsq
  obtain ⟨r,hr,hrd,he⟩ := mod_ordinate f u v (by omega) hp
  obtain ⟨g,hg⟩ := hrd
  have hn : g ≠ 0 := by intro h;exact notFSquare hd r (by rw [hg,h,mul_zero])
  have hdg : g.natDegree=3 := by
    have h := natDegree_sub_eq_left_of_natDegree_lt
      (show (r^2).natDegree < f.natDegree by rw [natDegree_pow];omega)
    rw [hg,natDegree_mul hu.ne_zero hn] at h
    omega
  have hm : g.Monic := by
    apply hu.of_mul_monic_left
    rw [←hg]
    apply hf.sub_of_left
    exact degree_lt_degree (by rw [natDegree_pow];omega)
  have hc := hir.prime.coprime_iff_not_dvd.mpr (hf.not_dvd_of_natDegree_lt hn (by omega))
  have hs := complement_square hf hd hir hu (by omega) hdg hg hsq
  have hg' := halveSmall hf hd hsep hm (by omega) (by omega) hc
    (show g ∣ f-r^2 by rw [hg];exact dvd_mul_left _ _) hs
  have hl : sectionY f r ≠ 0 := fun h => one_ne_zero
    (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)
  rw [he]
  exact halve_reverse_plain hd hl
    (pairDrop (u:=u) (g:=g) (v:=r) hsep (by linear_combination hg)) hg'

theorem halve_twist (hf : f.Monic) (hd : f.natDegree=7) (hir : Irreducible f)
    (hpt : f.eval a = b^2) (hb : b ≠ 0)
    (hu : u.Monic) (hi : u.natDegree ≤ 3) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((C a-X)*((-1)^u.natDegree*u)))) :
    HasHalf (pairIdeal f u v * pointIdeal f a b) := by
  obtain ⟨r,hr,h⟩ := point_attach hp hpt hb
  have hm := hu.mul (monic_X_sub_C a)
  have he : (u*(X-C a)).natDegree = u.natDegree+1 := by
    rw [natDegree_mul hu.ne_zero (monic_X_sub_C _).ne_zero,natDegree_X_sub_C]
  have hs : IsSquare (AdjoinRoot.mk f ((-1)^(u*(X-C a)).natDegree*(u*(X-C a)))) := by
    rw [he,pow_succ,show (-1:ℚ[X])^u.natDegree*(-1)*(u*(X-C a)) =
      (C a-X)*((-1)^u.natDegree*u) by ring]
    exact hsq
  have hh := halve_four hf hd hir hm (by omega) (by omega) hr hs
  rcases h with h|h
  · rwa [h]
  · have hc := productConjugate f hpt hb
    rw [conjugate_point] at hc
    have hl : embed f (X-C a) ≠ 0 := fun e => (monic_X_sub_C a).ne_zero (congrArg QuadraticAlgebra.re e)
    rw [←h,mul_comm] at hh
    rw [mul_comm]
    exact halve_reverse hd hl hc hh

end F57Half.Ideals
end
end
