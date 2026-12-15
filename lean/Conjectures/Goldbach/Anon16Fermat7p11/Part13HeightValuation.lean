import Conjectures.Goldbach.Anon16Fermat7p11.Part12Height

noncomputable section
namespace F711.HeightData.Valuative
open MvPolynomial

variable {F L ι κ : Type} [Field F] [Field L] (f : F →+* L)
    (x : ι → L) (i : ι)

def Ratios : Subring L :=
  { add_mem' := by
      rintro a b ⟨n,p,hp,ep⟩ ⟨m,q,hq,eq⟩
      have hx (r : ℕ) : ((X i : MvPolynomial ι F)^r).IsHomogeneous r := by
        simpa using (isHomogeneous_X F i).pow r
      refine ⟨n+m,p*X i^m+X i^n*q,(hp.mul (hx m)).add ((hx n).mul hq),?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,eval₂Hom_X',ep,eq,pow_add]
      ring
    carrier := {a | ∃ (n : ℕ) (p : MvPolynomial ι F),
      p.IsHomogeneous n ∧ eval₂Hom f x p = a * x i ^ n}
    zero_mem' := ⟨0,0,isHomogeneous_zero _ _ _,by simp⟩
    one_mem' := ⟨0,1,isHomogeneous_one _ _,by simp⟩
    neg_mem' := by
      rintro a ⟨n,p,hp,ep⟩
      exact ⟨n,-p,hp.neg,by rw [map_neg,ep,neg_mul]⟩
    mul_mem' := by
      rintro a b ⟨n,p,hp,ep⟩ ⟨m,q,hq,eq⟩
      exact ⟨n+m,p*q,hp.mul hq,by rw [map_mul,ep,eq,pow_add]; ring⟩ }

theorem lift_degree (a : Ratios f x i) :
    ∃ n, ∀ m : ℕ, n ≤ m → ∃ p : MvPolynomial ι F,
      p.IsHomogeneous m ∧ eval₂Hom f x p = a.val * x i ^ m := by
  obtain ⟨n,p,hp,ep⟩ := a.prop
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨p * X i ^ k,hp.mul (by simpa using (isHomogeneous_X F i).pow k),?_⟩
  rw [map_mul,map_pow,eval₂Hom_X',ep,pow_add,mul_assoc]

/-- The coordinates indexed by j have no common zero on any of the affine
charts of the projective closure. Test this by domination by valuation rings. -/
theorem lift_row [Fintype κ] (j : κ → ι)
    (h : ∀ V : ValuationSubring L, (∀ a, f a ∈ V) →
      ∃ k, V.valuation (x i) ≤ V.valuation (x (j k))) :
    ∃ n, ∀ m : ℕ, n ≤ m → ∃ q : κ → MvPolynomial ι F,
      (∀ k, (q k).IsHomogeneous m) ∧
      ∑ k, eval₂Hom f x (q k) * x (j k) = x i ^ (m+1) := by
  classical
  by_cases hi : x i = 0
  · exact ⟨0,fun m _ => ⟨fun _ => 0,fun _ => isHomogeneous_zero _ _ _,by simp [hi]⟩⟩
  let g : κ → Ratios f x i := fun k => ⟨x (j k) / x i,
    1,X (j k),isHomogeneous_X F _,by rw [eval₂Hom_X',pow_one,div_mul_cancel₀ _ hi]⟩
  have hone : (1 : Ratios f x i) ∈ Ideal.span (Set.range g) := by
    by_contra hn
    have hh := (Ideal.ne_top_iff_one _).mpr hn
    obtain ⟨V,hV,hM⟩ := Ideal.image_subset_nonunits_valuationSubring _ hh
    obtain ⟨k,hk⟩ := h V (fun a => hV (show f a ∈ Ratios f x i from
      ⟨0,C a,isHomogeneous_C _ _,by simp⟩))
    have hlt : x (j k) / x i ∈ V.nonunits := hM
      ⟨g k, Ideal.subset_span (Set.mem_range_self k),rfl⟩
    rw [V.mem_nonunits_iff,map_div₀,div_lt_one₀ (V.valuation.pos_iff.mpr hi)] at hlt
    exact (not_lt_of_ge hk) hlt
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  choose n hn using fun k => lift_degree f x i (a k)
  refine ⟨Finset.univ.sup n,fun m hm => ?_⟩
  choose q hq eq using fun k => hn k m ((Finset.le_sup (Finset.mem_univ k)).trans hm)
  have e : ∑ k, (a k).val * (x (j k) / x i) = 1 := by
    have e := congrArg (Ratios f x i).subtype ha
    rw [map_sum,map_one] at e
    exact e
  refine ⟨q,hq,?_⟩
  rw [← one_mul (x i ^ _),← e,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [eq,pow_succ]
  field_simp

theorem lift_matrix [Fintype ι] [Fintype κ] (j : κ → ι)
    (h : ∀ V : ValuationSubring L, (∀ a, f a ∈ V) →
      ∀ i, ∃ k, V.valuation (x i) ≤ V.valuation (x (j k))) :
    ∃ (m : ℕ) (q : ι × κ → MvPolynomial ι F), (∀ a, (q a).IsHomogeneous m) ∧
      ∀ i, ∑ k, eval₂Hom f x (q (i,k)) * x (j k) = x i ^ (m+1) := by
  choose n hn using fun i => lift_row f x i j (fun V hV => h V hV i)
  let m := Finset.univ.sup n
  choose q hq eq using fun i => hn i m (Finset.le_sup (Finset.mem_univ i))
  exact ⟨m,fun a => q a.1 a.2,fun a => hq a.1 a.2,eq⟩

end F711.HeightData.Valuative
end
