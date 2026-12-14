import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk035

-- FaltGlobalFixedBadOrbitLoss
section
open scoped BigOperators Padic
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
theorem padic_rat_cast_log_eq_finite_log (p : ℕ) [Fact (Nat.Prime p)]
    (q : ℚ) (hq : q≠0) :
    Real.log ‖(q:PadicAlgCl p)‖=ratFiniteLog q p := by
  rw [ratFiniteLog_eq_padic q hq p]
  congr 1
  rw [←map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact PadicAlgCl.norm_extends p _
theorem global_weighted_defect_with_fixed_bad_loss
    {Q : Type*} (S bad : Finset ℕ) (T : Finset Q)
    (coef deg : Q → ℝ) (n : ℝ) (normVal : Q → ℚ)
    (hN : ∀ q ∈ T, (normVal q).num.natAbs.factorization.support ⊆ S)
    (hD : ∀ q ∈ T, (normVal q).den.factorization.support ⊆ S)
    (hne : ∀ q ∈ T,normVal q≠0)
    (hdeg : ∑ q ∈ T,coef q*deg q=0)
    (hdegBound : ∑ q ∈ T,|coef q| *deg q≤n)
    (arch : Q → ℝ) (fin : ℕ → Q → ℝ) (a E : ℝ) (scale loss : ℕ → ℝ)
    (hn : 0≤n) (hE : 0≤E) (hloss : ∀ p ∈ bad,0≤loss p)
    (hArch : ∀ q ∈ T, |arch q-Real.log |(normVal q:ℝ)|-deg q*a|≤deg q*E)
    (hFin : ∀ p ∈ S,∀ q ∈ T,|fin p q-ratFiniteLog (normVal q) p-deg q*scale p|≤
      deg q*(if p∈bad then loss p else 0)) :
    |∑ q ∈ T,coef q*(arch q+∑ p ∈ S,fin p q)|≤n*(E+∑ p ∈ bad,loss p) := by
  let L : ℕ → ℝ := fun p => if p∈bad then loss p else 0
  have hL (p : ℕ) : 0≤L p := by
    by_cases hp : p∈bad
    · simpa only [L,if_pos hp] using hloss p hp
    · simp [L,hp]
  have hbig := global_weighted_closed_point_principal_defect S T coef deg n normVal
    hN hD hne hdeg hdegBound arch fin a E scale L hE (fun p _ => hL p) hArch hFin
  have hsub : S⊆S∪bad := Finset.subset_union_left
  have hsum : ∑ p ∈ S,L p ≤ ∑ p ∈ bad,loss p := by
    calc
      ∑ p ∈ S,L p ≤ ∑ p ∈ S∪bad,L p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hL i)
      _ = ∑ p ∈ bad,loss p := by
        have hsub' : bad⊆S∪bad := Finset.subset_union_right
        rw [← Finset.sum_subset hsub' (by
          intro p hp hnp
          simp [L,hnp])]
        exact Finset.sum_congr rfl (fun p hp => by simp [L,hp])
  exact hbig.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) hsum) hn)
end DotFaltGraphHomogenize
end

-- FaltActualOrbitRationalNormNonzero
section
open Polynomial
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
theorem rational_orbit_norm_nonzero_of_geometric_values
    {L : Type*} [Field L] (e : ℚ →+* L) (r a : ℚ[X])
    (hr : r.Monic) (hs : (r.map e).Splits)
    (h : ∀ z∈(r.map e).roots,(a.map e).eval z≠0) :
    Algebra.norm ℚ (AdjoinRoot.mk r a)≠0 := by
  intro hz
  have he := map_norm_mk e r a hr
  rw [norm_mk_eq_rootEval_of_split _ _ (hr.map e) hs,hz,map_zero] at he
  have hp : rootEval (r.map e) (a.map e)≠0 := by
    unfold rootEval
    apply Multiset.prod_ne_zero
    intro hzero
    obtain ⟨z,hz,hval⟩ := Multiset.mem_map.mp hzero
    exact h z hz hval
  exact hp he.symm
theorem rational_inverse_orbit_norm_nonzero
    {L : Type*} [Field L] (e : ℚ →+* L) (r a b : ℚ[X])
    (hr : r.Monic) (hs : (r.map e).Splits)
    (ha : ∀ z∈(r.map e).roots,(a.map e).eval z≠0)
    (hb : ∀ z∈(r.map e).roots,(b.map e).eval z≠0) :
    Algebra.norm ℚ (AdjoinRoot.mk r b) / Algebra.norm ℚ (AdjoinRoot.mk r a) ≠ 0 :=
  div_ne_zero (rational_orbit_norm_nonzero_of_geometric_values e r b hr hs hb)
    (rational_orbit_norm_nonzero_of_geometric_values e r a hr hs ha)
theorem arch_rat_cast_log_eq_real_abs (q : ℚ) :
    Real.log ‖(q:ℂ)‖=Real.log |(q:ℝ)| := by
  rw [←Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
end DotFaltGraphHomogenize
end

-- FaltCappedRationalSectionLocalHeight
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence DotFaltActualTensorJet
variable (g k : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
structure CappedRationalSection where
  D : ℚ[X]
  A : ℚ[X]
  B : ℚ[X]
  hnD : D≠0
  hnB : B≠0
  cop : IsCoprime A B
  hnN : A^2-B^2*(((X:ℚ[X])^(2*g+1)+C c))≠0
  hcap : 2*D.natDegree+(A^2-B^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree≤2*k
  hA : (D*A).natDegree≤k
  hB : (D*B).natDegree≤k-(g+1)
namespace CappedRationalSection
variable {g k c}
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def rawA (w : CappedRationalSection g k c) : ℚ[X] := w.D*w.A
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def rawB (w : CappedRationalSection g k c) : ℚ[X] := w.D*w.B
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def elt (w : CappedRationalSection g k c) : (CurveAffineIntegers g c) :=
  algebraMap ℚ[X] (CurveAffineIntegers g c) w.rawA+algebraMap ℚ[X] (CurveAffineIntegers g c) w.rawB*yA (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def ideal (w : CappedRationalSection g k c) : Ideal (CurveAffineIntegers g c) := Ideal.span {w.elt}
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def pad (w : CappedRationalSection g k c) : ℕ :=
  2*k-(2*w.D.natDegree+(w.A^2-w.B^2*(((X:ℚ[X])^(2*g+1)+C c))).natDegree)
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def localLog (w : CappedRationalSection g k c) (a b : K) : ℝ :=
  ((normalizedFactors w.ideal).map (fun q =>
    ((actualClosedOrbitPoints (K:=K) g c q).map (fun P =>
      Real.log (localProjectiveGraphDistance g a b P.1 P.2))).sum)).sum +
  (w.pad:ℝ)*Real.log (graphDistanceToInfinity g a b)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem exists_normalized_at_place (w : CappedRationalSection g k c) :
    ∃ σ : ℚ, σ≠0 ∧ ∃ s : NormalizedGraphSection g k (c:K),
      (∀ a b,s.value a b*(Rat.castHom K) σ=(w.rawA.map (Rat.castHom K)).eval a+(w.rawB.map (Rat.castHom K)).eval a*b) ∧
      ∀ a b : K,s.value a b≠0 → Real.log (s.graph a b)=w.localLog a b := by
  have hr (z : K) : ∃ y : K,y^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  let y := fun z => (hr z).choose
  have hy : ∀ z∈(w.D.map (Rat.castHom K)).roots,(y z)^2=((((X:K[X])^(2*g+1)+C (c:K)))).eval z := fun z _ => (hr z).choose_spec
  obtain ⟨σ,hσ,s,M,hval,hm,hlog⟩ := rational_section_normalized_actual_graph g k c
    w.D w.A w.B w.hnD w.hnB w.cop w.hnN w.hcap w.hA w.hB y hy
  refine ⟨σ,hσ,s,hval,?_⟩
  intro a b hv
  have hh (p : Ideal (CurveAffineIntegers g c)) (hp : p∈normalizedFactors w.ideal) :
      M p=actualClosedOrbitPoints (K:=K) g c p :=
    actualClosedOrbitPoints_matches g c (prime_of_normalized_factor _ hp) _ (hm p hp).1
      (hm p hp).2.1 (hm p hp).2.2
  rw [hlog a b hv]
  unfold localLog pad
  congr 2
  apply Multiset.map_congr rfl
  intro p hp
  rw [hh p hp]
end CappedRationalSection
end DotFaltMumford
end

-- FaltNormalizedGraphClosedOrbit
section
open Polynomial
namespace DotFaltIncidence
open DotFaltGraphHomogenize
variable {K : Type*} [NormedField K]
theorem normalized_graph_closed_orbit {g k : ℕ} {c : K}
    (e : ℚ →+* K) (r A₁ B₁ A₀ B₀ U V : ℚ[X]) (hr : r.Monic) (hs : (r.map e).Splits)
    (s₁ s₀ : NormalizedGraphSection g k c) (σ₁ σ₀ : ℚ) (h₁ : e σ₁≠0) (h₀ : e σ₀≠0)
    (hv₁ : ∀ a b,s₁.value a b*e σ₁=(A₁.map e).eval a+(B₁.map e).eval a*b)
    (hv₀ : ∀ a b,s₀.value a b*e σ₀=(A₀.map e).eval a+(B₀.map e).eval a*b)
    (hp : ∀ z∈(r.map e).roots,((orbitSectionValue A₁ B₁ U V).map e).eval z≠0)
    (hq : ∀ z∈(r.map e).roots,((orbitSectionValue A₀ B₀ U V).map e).eval z≠0)
    (hcurve : ∀ z∈(r.map e).roots,((V.map e).eval z)^2=((U.map e).eval z)^(2*g+1)+c)
    (E : ℝ) (hlocal : ∀ a b h : K,b^2=a^(2*g+1)+c → h≠0 →
      s₁.value a b≠0 → s₀.value a b≠0 → s₁.value a b*e σ₁=h*s₀.value a b*e σ₀ →
      |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
        (-Real.log ‖h‖+Real.log ‖e σ₁‖-Real.log ‖e σ₀‖)|≤E) :
    let F := fun a b => -Real.log (s₁.graph a b)+Real.log (s₀.graph a b)
    let Ω := Real.log ‖e σ₁‖-Real.log ‖e σ₀‖
    let N := (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₀ B₀ U V)))/
                  (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₁ B₁ U V)))
    |((r.map e).roots.map (fun z => F ((U.map e).eval z) ((V.map e).eval z))).sum -
      Real.log ‖e N‖ - (r.natDegree:ℝ)*Ω| ≤ (r.natDegree:ℝ)*E := by
  intro F Ω N
  apply signed_section_closed_orbit e r A₁ B₁ A₀ B₀ U V hr hs F Ω E hp hq
  intro z hz
  let x := (U.map e).eval z
  let y := (V.map e).eval z
  let p := (A₁.map e).eval x+(B₁.map e).eval x*y
  let q := (A₀.map e).eval x+(B₀.map e).eval x*y
  have hpn : p≠0 := by simpa only [p,x,y,orbit_section_value_eval] using hp z hz
  have hqn : q≠0 := by simpa only [q,x,y,orbit_section_value_eval] using hq z hz
  have hP : s₁.value x y*e σ₁=p := hv₁ x y
  have hQ : s₀.value x y*e σ₀=q := hv₀ x y
  have hP' : s₁.value x y≠0 := fun hz' => hpn (by rw [←hP,hz',zero_mul])
  have hQ' : s₀.value x y≠0 := fun hz' => hqn (by rw [←hQ,hz',zero_mul])
  have he : s₁.value x y*e σ₁=(p/q)*s₀.value x y*e σ₀ := by
    rw [mul_assoc,hP,hQ,div_mul_cancel₀ _ hqn]
  have h := hlocal x y (p/q) (hcurve z hz) (div_ne_zero hpn hqn) hP' hQ' he
  have hshift : -Real.log ‖p/q‖+Real.log ‖e σ₁‖-Real.log ‖e σ₀‖ =
      -Real.log ‖p/q‖+Ω := by dsimp [Ω]; ring
  rw [hshift] at h
  exact h
end DotFaltIncidence
end

-- FaltGraphClosedOrbitAtPlaces
section
open Polynomial
open scoped Padic
namespace DotFaltIncidence
open DotFaltGraphHomogenize
theorem arch_normalized_graph_closed_orbit
    (g k : ℕ) (hg : 0<g) (hk : g+1≤k)
    (c : ℚ) (hc : c≠0) :
    ∃ E : ℝ, 0≤E ∧
    let e := Rat.castHom (ℂ)
    ∀ (r A₁ B₁ A₀ B₀ U V : ℚ[X]) (hr : r.Monic)
    (s₁ s₀ : NormalizedGraphSection g k (c:ℂ)) (σ₁ σ₀ : ℚ),
    e σ₁≠0 → e σ₀≠0 →
    (∀ a b,s₁.value a b*e σ₁=(A₁.map e).eval a+(B₁.map e).eval a*b) →
    (∀ a b,s₀.value a b*e σ₀=(A₀.map e).eval a+(B₀.map e).eval a*b) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₁ B₁ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₀ B₀ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((V.map e).eval z)^2=((U.map e).eval z)^(2*g+1)+(c:ℂ)) →
    let F := fun a b => -Real.log (s₁.graph a b)+Real.log (s₀.graph a b)
    let Ω := Real.log ‖e σ₁‖-Real.log ‖e σ₀‖
    let N := (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₀ B₀ U V)))/
                  (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₁ B₁ U V)))
    |((r.map e).roots.map (fun z => F ((U.map e).eval z) ((V.map e).eval z))).sum -
      Real.log ‖e N‖ - (r.natDegree:ℝ)*Ω| ≤ (r.natDegree:ℝ)*E := by
  obtain ⟨E,hE,H⟩ := NormalizedGraphSection.arch_signed_full_section g k hg hk c hc
  refine ⟨E,hE,?_⟩
  intro e r A₁ B₁ A₀ B₀ U V hr s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve F Ω N
  have hh := normalized_graph_closed_orbit e r A₁ B₁ A₀ B₀ U V hr (IsAlgClosed.splits _)
    s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve E (by
      intro a b h hab hh h₁ h₀ hrel
      exact H
        a b (e σ₁) (e σ₀) h s₁ s₀ hab hσ₁ hσ₀ hh h₁ h₀ hrel)
  exact hh
theorem good_normalized_graph_closed_orbit
    (p : ℕ) [Fact (Nat.Prime p)] (g k : ℕ) (hg : 0<g) (hk : g+1≤k)
    (c : ℚ) (hc : ‖(c:PadicAlgCl p)‖=1) (h₂ : ‖(2:PadicAlgCl p)‖=1)
    (hd : ‖((2*g+1:ℕ):PadicAlgCl p)‖=1) :
    let e := Rat.castHom (PadicAlgCl p)
    ∀ (r A₁ B₁ A₀ B₀ U V : ℚ[X]) (hr : r.Monic)
    (s₁ s₀ : NormalizedGraphSection g k (c:PadicAlgCl p)) (σ₁ σ₀ : ℚ),
    e σ₁≠0 → e σ₀≠0 →
    (∀ a b,s₁.value a b*e σ₁=(A₁.map e).eval a+(B₁.map e).eval a*b) →
    (∀ a b,s₀.value a b*e σ₀=(A₀.map e).eval a+(B₀.map e).eval a*b) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₁ B₁ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₀ B₀ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((V.map e).eval z)^2=((U.map e).eval z)^(2*g+1)+(c:PadicAlgCl p)) →
    let F := fun a b => -Real.log (s₁.graph a b)+Real.log (s₀.graph a b)
    let Ω := Real.log ‖e σ₁‖-Real.log ‖e σ₀‖
    let N := (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₀ B₀ U V)))/
                  (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₁ B₁ U V)))
    |((r.map e).roots.map (fun z => F ((U.map e).eval z) ((V.map e).eval z))).sum -
      Real.log ‖e N‖ - (r.natDegree:ℝ)*Ω| ≤ 0 := by
  intro e r A₁ B₁ A₀ B₀ U V hr s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve F Ω N
  have hh := normalized_graph_closed_orbit e r A₁ B₁ A₀ B₀ U V hr (IsAlgClosed.splits _)
    s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve 0 (by
      intro a b h hab hh h₁ h₀ hrel
      exact NormalizedGraphSection.good_signed_full_section p g k hg hk (c:PadicAlgCl p) hc h₂ hd
        a b (e σ₁) (e σ₀) h s₁ s₀ hab hσ₁ hσ₀ hh h₁ h₀ hrel
        (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _))
  simpa only [mul_zero] using hh
theorem finite_normalized_graph_closed_orbit
    (g k : ℕ) (hg : 0<g) (hk : g+1≤k)
    (c : ℚ) (hc : c≠0) (νQ : ℚ → ℝ) (hνQ : ∀ q,0≤νQ q) :
    ∃ E : ℝ, 0≤E ∧ ∀ (L : Type) [NormedField L] [CharZero L]
    (hL : ∀ q : ℚ,‖(q:L)‖=νQ q) (hna : IsNonarchimedean (norm : L → ℝ)),
    ‖(c:L)‖≤1 →
    let e := Rat.castHom (L)
    ∀ (r A₁ B₁ A₀ B₀ U V : ℚ[X]) (hr : r.Monic)
    (s₁ s₀ : NormalizedGraphSection g k (c:L)) (σ₁ σ₀ : ℚ),
    e σ₁≠0 → e σ₀≠0 →
    (∀ a b,s₁.value a b*e σ₁=(A₁.map e).eval a+(B₁.map e).eval a*b) →
    (∀ a b,s₀.value a b*e σ₀=(A₀.map e).eval a+(B₀.map e).eval a*b) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₁ B₁ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((orbitSectionValue A₀ B₀ U V).map e).eval z≠0) →
    (∀ z∈(r.map e).roots,((V.map e).eval z)^2=((U.map e).eval z)^(2*g+1)+(c:L)) →
    (r.map e).Splits → s₁.D.Splits → s₀.D.Splits → s₁.n.Splits → s₀.n.Splits →
    let F := fun a b => -Real.log (s₁.graph a b)+Real.log (s₀.graph a b)
    let Ω := Real.log ‖e σ₁‖-Real.log ‖e σ₀‖
    let N := (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₀ B₀ U V)))/
                  (Algebra.norm ℚ (AdjoinRoot.mk r (orbitSectionValue A₁ B₁ U V)))
    |((r.map e).roots.map (fun z => F ((U.map e).eval z) ((V.map e).eval z))).sum -
      Real.log ‖e N‖ - (r.natDegree:ℝ)*Ω| ≤ (r.natDegree:ℝ)*E := by
  obtain ⟨E,hE,H⟩ := NormalizedGraphSection.finite_signed_full_section g k hg hk c hc νQ hνQ
  refine ⟨E,hE,?_⟩
  intro L _ _ hL hna hcL e r A₁ B₁ A₀ B₀ U V hr s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve hs hd₁ hd₀ hn₁ hn₀ F Ω N
  have hh := normalized_graph_closed_orbit e r A₁ B₁ A₀ B₀ U V hr hs
    s₁ s₀ σ₁ σ₀ hσ₁ hσ₀ hV₁ hV₀ hp hq hcurve E (by
      intro a b h hab hh h₁ h₀ hrel
      exact H L hL hna hcL
        a b (e σ₁) (e σ₀) h s₁ s₀ hab hσ₁ hσ₀ hh h₁ h₀ hrel hd₁ hd₀ hn₁ hn₀)
  exact hh
end DotFaltIncidence
end

-- FaltActualCurveFixedBadPrimes
section
open Polynomial
open scoped Padic
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltGraphHomogenize
def actualCurveBadPrimes (g : ℕ) (c : ℤ) : Finset ℕ :=
  let D := 2*(2*(g:ℤ)+1)*c
  (Finset.range (D.natAbs+1)).filter (fun p => p.Prime ∧ (p:ℤ)∣D)
theorem outside_curve_bad_primes_unit (g p : ℕ) [Fact (Nat.Prime p)]
    (c : ℤ) (hc : c≠0) (hP : p∉actualCurveBadPrimes g c) :
    ‖(c:PadicAlgCl p)‖=1 ∧ ‖(2:PadicAlgCl p)‖=1 ∧ ‖((2*g+1:ℕ):PadicAlgCl p)‖=1 := by
  apply closed_point_good_discriminant_units
  intro hd
  let D := 2*(2*(g:ℤ)+1)*c
  have hD : D≠0 := mul_ne_zero (mul_ne_zero (by decide) (by positivity)) hc
  have hpos : 0<D.natAbs := Int.natAbs_pos.mpr hD
  have hdiv : p∣D.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  apply hP
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hdiv)),Fact.out,hd⟩
theorem actual_integral_curve_finite_norm_le_one (p : ℕ) [Fact (Nat.Prime p)] (c : ℤ) :
    ‖((c:ℚ):PadicAlgCl p)‖≤1 := by
  push_cast
  exact closedPointAbsoluteValue_le_one p (c:ClosedPointIntegers p)
end DotFaltIncidence
end

-- FaltActualSignedOrbitEstimate
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic
namespace DotFaltMumford
open DotFaltAffineIntegral DotFaltReciprocity DotFaltInvolution DotFaltIncidence DotFaltGraphHomogenize
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def actualInverseOrbitNorm (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) : ℚ :=
  let C := actualOrbitChart g c P hP
  Algebra.norm ℚ (AdjoinRoot.mk C.r (orbitSectionValue w₀.rawA w₀.rawB C.U C.V)) /
    Algebra.norm ℚ (AdjoinRoot.mk C.r (orbitSectionValue w₁.rawA w₁.rawB C.U C.V))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def signedActualOrbitLog (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  ((actualClosedOrbitPoints (K:=K) g c P).map
    (fun z => -w₁.localLog z.1 z.2+w₀.localLog z.1 z.2)).sum
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_orbit_raw_eval_ne_zero (w : CappedRationalSection g k c) (P : Ideal (CurveAffineIntegers g c))
    (hP : Prime P) (hw : w.elt∉P) :
    let C := actualOrbitChart g c P hP
    ∀ z∈(C.r.map (Rat.castHom K)).roots,((orbitSectionValue w.rawA w.rawB C.U C.V).map (Rat.castHom K)).eval z≠0 := by
  intro C
  obtain ⟨_,hC,hMap⟩ := C.orbit K
  apply section_value_nonzero_on_actual_orbit g c (Fact.out : c≠0) P C.r C.U C.V _ _ hw
  intro z hz
  let q := ((C.U.map (Rat.castHom K)).eval z,(C.V.map (Rat.castHom K)).eval z)
  have hq : q∈chartRootPoints C.r C.U C.V := Multiset.mem_map.mpr ⟨z,hz,rfl⟩
  have hqc := hC q hq
  exact ⟨hqc,(hMap q hqc).mp hq⟩
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_inverse_orbit_norm_nonzero (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (h₁ : w₁.elt∉P) (h₀ : w₀.elt∉P) :
    actualInverseOrbitNorm w₁ w₀ P hP≠0 := by
  let C := actualOrbitChart g c P hP
  exact rational_inverse_orbit_norm_nonzero (Rat.castHom ℂ) C.r _ _ C.monic
    (IsAlgClosed.splits _) (actual_orbit_raw_eval_ne_zero (K:=ℂ) w₁ P hP h₁)
    (actual_orbit_raw_eval_ne_zero (K:=ℂ) w₀ P hP h₀)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_signed_orbit_estimate_at_place
    (w₁ w₀ : CappedRationalSection g k c) (E : ℝ)
    (H : ∀ (s₁ s₀ : NormalizedGraphSection g k (c:K)) (a b σ₁ σ₀ h : K),
      b^2=a^(2*g+1)+(c:K) → σ₁≠0 → σ₀≠0 → h≠0 →
      s₁.value a b≠0 → s₀.value a b≠0 → s₁.value a b*σ₁=h*s₀.value a b*σ₀ →
      |(-Real.log (s₁.graph a b)+Real.log (s₀.graph a b))-
        (-Real.log ‖h‖+Real.log ‖σ₁‖-Real.log ‖σ₀‖)|≤E) :
    ∃ Ω : ℝ,∀ (P : Ideal (CurveAffineIntegers g c)) (hp : Prime P),w₁.elt∉P → w₀.elt∉P →
      let d := (Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)
      |signedActualOrbitLog (K:=K) w₁ w₀ P-Real.log ‖(Rat.castHom K) (actualInverseOrbitNorm w₁ w₀ P hp)‖-d*Ω|≤d*E := by
  obtain ⟨σ₁,hσ₁,s₁,hv₁,hlog₁⟩ := CappedRationalSection.exists_normalized_at_place (K:=K) w₁
  obtain ⟨σ₀,hσ₀,s₀,hv₀,hlog₀⟩ := CappedRationalSection.exists_normalized_at_place (K:=K) w₀
  refine ⟨Real.log ‖(Rat.castHom K) σ₁‖-Real.log ‖(Rat.castHom K) σ₀‖,?_⟩
  intro P hP h₁ h₀ d
  let C := actualOrbitChart g c P hP
  have hs₁ : (Rat.castHom K) σ₁≠0 := by simpa only [map_zero] using (Rat.castHom K).injective.ne hσ₁
  have hs₀ : (Rat.castHom K) σ₀≠0 := by simpa only [map_zero] using (Rat.castHom K).injective.ne hσ₀
  have hw₁ := actual_orbit_raw_eval_ne_zero (K:=K) w₁ P hP h₁
  have hw₀ := actual_orbit_raw_eval_ne_zero (K:=K) w₀ P hP h₀
  have hcurve (z : K) (hz : z∈(C.r.map (Rat.castHom K)).roots) :
      ((C.V.map (Rat.castHom K)).eval z)^2=((C.U.map (Rat.castHom K)).eval z)^(2*g+1)+(c:K) := by
    obtain ⟨_,hCurve,_⟩ := C.orbit K
    have hq : ((C.U.map (Rat.castHom K)).eval z,(C.V.map (Rat.castHom K)).eval z)∈chartRootPoints C.r C.U C.V :=
      Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    simpa only [eval_add,eval_pow,eval_X,eval_C] using hCurve _ hq
  have hh := normalized_graph_closed_orbit (Rat.castHom K) C.r w₁.rawA w₁.rawB w₀.rawA w₀.rawB C.U C.V
    C.monic (IsAlgClosed.splits _) s₁ s₀ σ₁ σ₀ hs₁ hs₀ hv₁ hv₀ hw₁ hw₀ hcurve E
    (fun a b h hab => H s₁ s₀ a b ((Rat.castHom K) σ₁) ((Rat.castHom K) σ₀) h hab hs₁ hs₀)
  have hdeg : (C.r.natDegree:ℝ)=d := by
    change (C.r.natDegree:ℝ)=(Module.finrank ℚ ((CurveAffineIntegers g c) ⧸ P):ℝ)
    exact_mod_cast C.deg_eq
  dsimp only at hh
  rw [hdeg] at hh
  have hsum : ((C.r.map (Rat.castHom K)).roots.map (fun z =>
      -Real.log (s₁.graph ((C.U.map (Rat.castHom K)).eval z) ((C.V.map (Rat.castHom K)).eval z))+
       Real.log (s₀.graph ((C.U.map (Rat.castHom K)).eval z) ((C.V.map (Rat.castHom K)).eval z)))).sum=
       signedActualOrbitLog (K:=K) w₁ w₀ P := by
    unfold signedActualOrbitLog
    rw [actualClosedOrbitPoints_prime g c P hP,chartRootPoints,Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    let a := (C.U.map (Rat.castHom K)).eval z
    let b := (C.V.map (Rat.castHom K)).eval z
    have hn₁ : s₁.value a b≠0 := by
      intro hh
      have h := hw₁ z hz
      rw [orbit_section_value_eval] at h
      exact h (by change (w₁.rawA.map (Rat.castHom K)).eval a+(w₁.rawB.map (Rat.castHom K)).eval a*b=0; rw [←hv₁,hh,zero_mul])
    have hn₀ : s₀.value a b≠0 := by
      intro hh
      have h := hw₀ z hz
      rw [orbit_section_value_eval] at h
      exact h (by change (w₀.rawA.map (Rat.castHom K)).eval a+(w₀.rawB.map (Rat.castHom K)).eval a*b=0; rw [←hv₀,hh,zero_mul])
    change -Real.log (s₁.graph a b)+Real.log (s₀.graph a b)=-w₁.localLog a b+w₀.localLog a b
    rw [hlog₁ a b hn₁,hlog₀ a b hn₀]
  rw [←hsum]
  exact hh
end DotFaltMumford
end

-- FaltActualOrbitAllPlaceEstimates
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic
namespace DotFaltMumford
open DotFaltIncidence DotFaltGraphHomogenize DotFaltReciprocity
variable (g k : ℕ) [Fact (Odd (2*g+1))]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance (c : ℚ) : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_signed_orbit_arch (c : ℚ) [Fact (c≠0)] (hg : 0<g) (hk : g+1≤k) :
    ∃ E : ℝ,0≤E ∧ ∀ (w₁ w₀ : CappedRationalSection g k c),
    ∃ Ω : ℝ,∀ (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P), w₁.elt∉P → w₀.elt∉P →
      let d := (Module.finrank ℚ (CurveAffineIntegers g c ⧸ P):ℝ)
      |signedActualOrbitLog (K:=ℂ) w₁ w₀ P-Real.log |(actualInverseOrbitNorm w₁ w₀ P hP:ℝ)|-d*Ω|≤d*E := by
  obtain ⟨E,hE,h⟩ := NormalizedGraphSection.arch_signed_full_section g k hg hk c (Fact.out : c≠0)
  refine ⟨E,hE,?_⟩
  intro w₁ w₀
  obtain ⟨Ω,hΩ⟩ := actual_signed_orbit_estimate_at_place (K:=ℂ) w₁ w₀ E
    (fun s₁ s₀ a b σ₁ σ₀ t => h a b σ₁ σ₀ t s₁ s₀)
  refine ⟨Ω,?_⟩
  intro P hP h₁ h₀
  simpa only [show ∀ q : ℚ,(Rat.castHom ℂ) q=(q:ℂ) from fun _ => rfl,
    arch_rat_cast_log_eq_real_abs] using hΩ P hP h₁ h₀
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_signed_orbit_finite_good (c : ℤ) [Fact ((c:ℚ)≠0)]
    (hg : 0<g) (hk : g+1≤k) (p : ℕ) [Fact (Nat.Prime p)]
    (hgood : p∉actualCurveBadPrimes g c)
    (w₁ w₀ : CappedRationalSection g k (c:ℚ)) :
    ∃ Ω : ℝ,∀ (P : Ideal (CurveAffineIntegers g (c:ℚ))) (hP : Prime P),w₁.elt∉P → w₀.elt∉P →
      let d := (Module.finrank ℚ (CurveAffineIntegers g (c:ℚ) ⧸ P):ℝ)
      |signedActualOrbitLog (K:=PadicAlgCl p) w₁ w₀ P-ratFiniteLog (actualInverseOrbitNorm w₁ w₀ P hP) p-d*Ω|≤0 := by
  have hc : c≠0 := by exact_mod_cast (Fact.out : (c:ℚ)≠0)
  obtain ⟨hcUnit,h₂,hgUnit⟩ := outside_curve_bad_primes_unit g p c hc hgood
  have hcL : ‖((c:ℚ):PadicAlgCl p)‖=1 := by exact_mod_cast hcUnit
  obtain ⟨Ω,hΩ⟩ := actual_signed_orbit_estimate_at_place (K:=PadicAlgCl p) w₁ w₀ 0 (by
    intro s₁ s₀ a b σ₁ σ₀ t hab hs₁ hs₀ ht hv₁ hv₀ he
    exact NormalizedGraphSection.good_signed_full_section p g k hg hk ((c:ℚ):PadicAlgCl p)
      hcL h₂ hgUnit a b σ₁ σ₀ t s₁ s₀ hab hs₁ hs₀ ht hv₁ hv₀ he
      (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _))
  refine ⟨Ω,?_⟩
  intro P hP h₁ h₀
  have hn := actual_inverse_orbit_norm_nonzero w₁ w₀ P hP h₁ h₀
  simpa only [show ∀ q : ℚ,(Rat.castHom (PadicAlgCl p)) q=(q:PadicAlgCl p) from fun _ => rfl,
    padic_rat_cast_log_eq_finite_log p _ hn,mul_zero] using hΩ P hP h₁ h₀
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_signed_orbit_finite_uniform (c : ℤ) [Fact ((c:ℚ)≠0)]
    (hg : 0<g) (hk : g+1≤k) (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ E : ℝ,0≤E ∧ ∀ (w₁ w₀ : CappedRationalSection g k (c:ℚ)),
    ∃ Ω : ℝ,∀ (P : Ideal (CurveAffineIntegers g (c:ℚ))) (hP : Prime P), w₁.elt∉P → w₀.elt∉P →
      let d := (Module.finrank ℚ (CurveAffineIntegers g (c:ℚ) ⧸ P):ℝ)
      |signedActualOrbitLog (K:=PadicAlgCl p) w₁ w₀ P-ratFiniteLog (actualInverseOrbitNorm w₁ w₀ P hP) p-d*Ω|≤d*E := by
  let νQ := fun q : ℚ => ‖(q:PadicAlgCl p)‖
  obtain ⟨E,hE,h⟩ := NormalizedGraphSection.finite_signed_full_section g k hg hk (c:ℚ)
    (Fact.out : (c:ℚ)≠0) νQ (fun _ => norm_nonneg _)
  refine ⟨E,hE,?_⟩
  intro w₁ w₀
  have hcL := actual_integral_curve_finite_norm_le_one p c
  obtain ⟨Ω,hΩ⟩ := actual_signed_orbit_estimate_at_place (K:=PadicAlgCl p) w₁ w₀ E (by
    intro s₁ s₀ a b σ₁ σ₀ t hab hs₁ hs₀ ht hv₁ hv₀ he
    exact h (PadicAlgCl p) (fun _ => rfl) (PadicAlgCl.isNonarchimedean p) hcL
      a b σ₁ σ₀ t s₁ s₀ hab hs₁ hs₀ ht hv₁ hv₀ he
      (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _))
  refine ⟨Ω,?_⟩
  intro P hP h₁ h₀
  have hn := actual_inverse_orbit_norm_nonzero w₁ w₀ P hP h₁ h₀
  simpa only [show ∀ q : ℚ,(Rat.castHom (PadicAlgCl p)) q=(q:PadicAlgCl p) from fun _ => rfl,
    padic_rat_cast_log_eq_finite_log p _ hn] using hΩ P hP h₁ h₀
end DotFaltMumford
end

-- FaltNestedUnitDistances
section
namespace DotFaltReciprocity
variable {K : Type*} [NormedField K]
theorem each_distance_one_of_nested_norm_unit
    {I J : Type*} (s : Multiset I) (t : Multiset J) (F : I → J → K) (δ : I → J → ℝ)
    (hδ : ∀ i∈s,∀ j∈t,δ i j≤1)
    (hF : ∀ i∈s,∀ j∈t,‖F i j‖≤δ i j)
    (hn : ‖(s.map fun i => (t.map (F i)).prod).prod‖=1) :
    ∀ i∈s,∀ j∈t,δ i j=1 := by
  let ν : K →* ℝ := {toFun := norm, map_one' := norm_one, map_mul' := norm_mul}
  let f (i : I) (j : J) := ‖F i j‖
  let D (i : I) := (t.map (f i)).prod
  have hprod (i : I) : ν ((t.map (F i)).prod)=D i := by
    rw [map_multiset_prod,Multiset.map_map]
    rfl
  have hD : (s.map D).prod=1 := by
    change ν ((s.map fun i => (t.map (F i)).prod).prod)=1 at hn
    rw [map_multiset_prod,Multiset.map_map] at hn
    simpa only [Function.comp_apply,hprod] using hn
  have hD₀ (i : I) : 0≤D i := by rw [←hprod]; exact norm_nonneg ((t.map (F i)).prod)
  have hD₁ (i : I) (hi : i∈s) : D i≤1 := by
    have ht : ∀ j∈t,f i j≤1 := fun j hj => (hF i hi j hj).trans (hδ i hi j hj)
    have aux (u : Multiset J) (hu : ∀ j∈u,f i j≤1) : (u.map (f i)).prod≤1 := by
      induction u using Multiset.induction_on with
      | empty => simp
      | cons j u ih =>
        rw [Multiset.map_cons,Multiset.prod_cons]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ih (fun z hz => hu z (Multiset.mem_cons_of_mem hz)))).trans
          (hu j (by simp))
    exact aux t ht
  intro i hi j hj
  have hi' := each_factor_one_of_unit_product s D (fun i _ => hD₀ i) hD₁ hD i hi
  have hj' := each_factor_one_of_unit_product t (f i) (fun x _ => norm_nonneg _)
    (fun z hz => (hF i hi z hz).trans (hδ i hi z hz)) hi' j hj
  exact le_antisymm (hδ i hi j hj) (hj' ▸ hF i hi j hj)
end DotFaltReciprocity
end

-- FaltActualGraphPairGroundWitness
section
open Polynomial
namespace DotFaltReciprocity
noncomputable def graphPairWitness (U V U' V' : ℚ[X]) (τ : ℚ) : (ℚ[X])[X] :=
  U'.map C-C U+C (C τ)*(V'.map C-C V)
theorem graph_pair_witness_eval {L : Type*} [Field L] (e : ℚ →+* L)
    (U V U' V' : ℚ[X]) (τ : ℚ) (a b : L) :
    ((graphPairWitness U V U' V' τ).map (eval₂RingHom e a)).eval b =
      ((U'.map e).eval b-(U.map e).eval a)+e τ*((V'.map e).eval b-(V.map e).eval a) := by
  let j := eval₂RingHom e a
  have hj : j.comp C=e := by
    apply RingHom.ext
    intro t
    change (C t : ℚ[X]).eval₂ e a = e t
    simp
  have he (P : ℚ[X]) : j P=(P.map e).eval a := by rw [eval_map]; rfl
  have hτ : j (C τ)=e τ := by
    change (C τ : ℚ[X]).eval₂ e a = e τ
    simp
  change ((graphPairWitness U V U' V' τ).map j).eval b=_
  simp only [graphPairWitness, Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_map,hj,eval_add,eval_sub,eval_mul,eval_C,hτ,he]
theorem exists_graph_pair_ground_witness (r s U V U' V' : ℚ[X]) (hr : r.Monic) (hs : s.Monic)
    [Nontrivial (AdjoinRoot r)]
    (hsep : ∀ a∈(r.map (Rat.castHom ℂ)).roots,∀ b∈(s.map (Rat.castHom ℂ)).roots,
      ((U.map (Rat.castHom ℂ)).eval a,(V.map (Rat.castHom ℂ)).eval a) ≠
        ((U'.map (Rat.castHom ℂ)).eval b,(V'.map (Rat.castHom ℂ)).eval b)) :
    ∃ τ E : ℚ, E≠0 ∧
      ∀ (L : Type) [Field L] (e : ℚ →+* L),
        (r.map e).Splits → (s.map e).Splits →
        e E = (((r.map e).roots).map fun a => (((s.map e).roots).map fun b =>
          ((U'.map e).eval b-(U.map e).eval a)+e τ*((V'.map e).eval b-(V.map e).eval a)).prod).prod := by
  classical
  let e := Rat.castHom ℂ
  let J := (r.map e).roots.toFinset ×ˢ (s.map e).roots.toFinset
  let dx := fun i : ℂ × ℂ => (U'.map e).eval i.2-(U.map e).eval i.1
  let dy := fun i : ℂ × ℂ => (V'.map e).eval i.2-(V.map e).eval i.1
  let m := fun i : ℂ × ℂ => ![dx i,dy i]
  have hd : ∀ i∈J,∃ j : Fin 2,m i j≠0 := by
    intro i hi
    rcases Finset.mem_product.mp hi with ⟨ha,hb⟩
    have hne := hsep i.1 (Multiset.mem_toFinset.mp ha) i.2 (Multiset.mem_toFinset.mp hb)
    by_cases hx : dx i=0
    · refine ⟨1,?_⟩
      change dy i≠0
      intro hy
      exact hne (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    · exact ⟨0,hx⟩
  obtain ⟨τ,hτ⟩ := exists_ground_linear_form_nonzero_on_finite_family e J 2 m hd
  have hh : ∀ a∈(r.map e).roots,∀ b∈(s.map e).roots,
      dx (a,b)+e τ*dy (a,b)≠0 := by
    intro a ha b hb
    have h := hτ (a,b)
      (Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ha,Multiset.mem_toFinset.mpr hb⟩)
    simpa [Fin.sum_univ_two,m,mul_comm] using h
  let P := graphPairWitness U V U' V' τ
  let E := Algebra.norm ℚ (Algebra.norm (AdjoinRoot r) (AdjoinRoot.mk
    (s.map (AdjoinRoot.of r)) (P.map (AdjoinRoot.mk r))))
  have hbase (L : Type) [Field L] (j : ℚ →+* L) (jr : (r.map j).Splits) (js : (s.map j).Splits) :
      j E=(((r.map j).roots).map fun a => (((s.map j).roots).map fun b =>
        ((U'.map j).eval b-(U.map j).eval a)+j τ*((V'.map j).eval b-(V.map j).eval a)).prod).prod := by
    have h := iterated_rational_norm_eq_root_pairs j r s hr hs jr js P
    dsimp only at h
    simpa only [E,rootEval,P,graph_pair_witness_eval] using h
  refine ⟨τ,E,?_,hbase⟩
  intro hzero
  have hb := hbase ℂ e (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  rw [hzero,map_zero] at hb
  have hp : (((r.map e).roots).map fun a => (((s.map e).roots).map fun b =>
       dx (a,b)+e τ*dy (a,b)).prod).prod≠0 := by
    apply Multiset.prod_ne_zero
    intro hmem
    obtain ⟨a,ha,hea⟩ := Multiset.mem_map.mp hmem
    have hi : (((s.map e).roots).map fun b => dx (a,b)+e τ*dy (a,b)).prod≠0 := by
      apply Multiset.prod_ne_zero
      intro hm
      obtain ⟨b,hb,he⟩ := Multiset.mem_map.mp hm
      exact hh a ha b hb he
    exact hi hea
  exact hp hb.symm
end DotFaltReciprocity
end

-- FaltActualGraphPairUnitSupport
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltActualTensorJet
theorem padic_graph_witness_unit_outside_support
    (p : ℕ) [Fact (Nat.Prime p)] (q : ℚ) (hq : q≠0)
    (hd : p∉q.den.factorization.support) (hn : p∉q.num.natAbs.factorization.support) :
    ‖(q:PadicAlgCl p)‖=1 := by
  have hlog := DotFaltGraphHomogenize.padic_rat_cast_log_eq_finite_log p q hq
  have hd' : q.den.factorization p=0 := by simpa only [Finsupp.notMem_support_iff] using hd
  have hn' : q.num.natAbs.factorization p=0 := by simpa only [Finsupp.notMem_support_iff] using hn
  have hl : Real.log ‖(q:PadicAlgCl p)‖=0 := by
    simpa [ratFiniteLog,DotFaltChordal.facLog,hd',hn'] using hlog
  have hh := congrArg Real.exp hl
  have hp : 0<‖(q:PadicAlgCl p)‖ := norm_pos_iff.mpr (by exact_mod_cast hq)
  simpa only [Real.exp_log hp,Real.exp_zero] using hh
theorem graph_orbit_distances_one_of_unit
    {K : Type*} [NormedField K] (hna : IsNonarchimedean (norm : K → ℝ))
    (g : ℕ) {I J : Type*} (s : Multiset I) (t : Multiset J)
    (x y : I → K) (z w : J → K) (τ : K) (hτ : ‖τ‖≤1)
    (hx : ∀ i∈s,‖x i‖≤1) (hy : ∀ i∈s,‖y i‖≤1)
    (hz : ∀ j∈t,‖z j‖≤1) (hw : ∀ j∈t,‖w j‖≤1)
    (hn : ‖(s.map fun i => (t.map fun j => z j-x i+τ*(w j-y i)).prod).prod‖=1) :
    ∀ i∈s,∀ j∈t,localProjectiveGraphDistance g (x i) (y i) (z j) (w j)=1 := by
  let F := fun i j => z j-x i+τ*(w j-y i)
  let δ := fun i j => localProjectiveGraphDistance g (x i) (y i) (z j) (w j)
  have hδ (i : I) (hi : i∈s) (j : J) (hj : j∈t) :
      δ i j=max ‖z j-x i‖ ‖w j-y i‖ := by
    change localProjectiveGraphDistance g (x i) (y i) (z j) (w j)=_
    rw [local_graph_distance_of_wedge_max _ _ _ _ _
      (max ‖z j-x i‖ ‖w j-y i‖)
      (nonarch_wedge_max_of_power_ordinate hna _ _ _ _ _ (hx i hi) (hz j hj) (hy i hi) (hw j hj)),
      max_eq_left (hx i hi),max_eq_left (hz j hj)]
    simp
  refine each_distance_one_of_nested_norm_unit s t F δ ?_ ?_ hn
  · intro i hi j hj
    rw [hδ i hi j hj]
    apply max_le
    · rw [sub_eq_add_neg]
      exact (hna _ _).trans (by rw [norm_neg]; exact max_le (hz j hj) (hx i hi))
    · rw [sub_eq_add_neg]
      exact (hna _ _).trans (by rw [norm_neg]; exact max_le (hw j hj) (hy i hi))
  · intro i hi j hj
    rw [hδ i hi j hj]
    refine (hna _ _).trans (max_le (le_max_left _ _) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans (le_max_right _ _)
end DotFaltReciprocity
end

-- FaltMonicSupportRootHeight
section
open Polynomial
namespace DotFaltReciprocity
theorem monic_split_gauss_root_height
    {K : Type*} [NormedField K] (hna : IsNonarchimedean (norm : K → ℝ))
    (P : K[X]) (hm : P.Monic) (hs : P.Splits) :
    P.gaussNorm (normRingSeminorm K) 1 =
      (P.roots.map fun z => max 1 ‖z‖).prod := by
  rw [←gauss_measure_apply hna]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  rw [map_multiset_prod,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply,gauss_measure_apply]
  rw [sub_eq_add_neg,←map_neg,show (X:K[X])=C 1*X by simp,
    gauss_linear_eq_max_norm,norm_one,norm_neg]
theorem monic_split_mahler_root_height
    (P : ℂ[X]) (hm : P.Monic) :
    P.mahlerMeasure=(P.roots.map fun z => max 1 ‖z‖).prod := by
  let μ := archMahlerMeasure
  change μ P=_
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
  rw [map_multiset_prod,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  exact mahlerMeasure_X_sub_C z
end DotFaltReciprocity
end

-- FaltIntegralMonicSupportRoots
section
open Polynomial
namespace DotFaltReciprocity
theorem all_split_monic_roots_integral
    {K : Type*} [NormedField K] (hna : IsNonarchimedean (norm : K → ℝ))
    (P : K[X]) (hm : P.Monic) (hs : P.Splits)
    (hcoeff : ∀ i,‖P.coeff i‖≤1) :
    ∀ z∈P.roots,‖z‖≤1 := by
  let f := fun z : K => max 1 ‖z‖
  have h₁ (z : K) : 1≤f z := le_max_left _ _
  have hprod (s : Multiset K) : 1≤(s.map f).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h₁ z) ih
  have hval (s : Multiset K) : ∀ z∈s, f z≤(s.map f).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro w hw
      rw [Multiset.map_cons,Multiset.prod_cons]
      rcases Multiset.mem_cons.mp hw with rfl|hw
      · exact le_mul_of_one_le_right (zero_le_one.trans (h₁ w)) (hprod s)
      · exact (ih w hw).trans (le_mul_of_one_le_left (zero_le_one.trans (hprod s)) (h₁ z))
  have hNorm : P.gaussNorm (normRingSeminorm K) 1≤1 := by
    obtain ⟨i,hi⟩ := exists_eq_gaussNorm (normRingSeminorm K) 1 P
    rw [hi,one_pow,mul_one]
    exact hcoeff i
  rw [monic_split_gauss_root_height hna P hm hs] at hNorm
  intro z hz
  exact (le_max_right _ _).trans ((hval P.roots z hz).trans hNorm)
end DotFaltReciprocity
end

-- FaltActualGraphOrbitFiniteSupport
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltActualTensorJet
theorem padic_rat_integral_outside_den (p : ℕ) [Fact (Nat.Prime p)] (q : ℚ)
    (hp : p∉q.den.factorization.support) : ‖(q:PadicAlgCl p)‖≤1 := by
  have hp' : q.den.factorization p=0 := by simpa only [Finsupp.notMem_support_iff] using hp
  have hlog := DotFaltChordal.padic_rat_log_max_one (p:=p) q
  rw [hp',Nat.cast_zero,zero_mul] at hlog
  have hh := congrArg Real.exp hlog
  rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _)),Real.exp_zero] at hh
  rw [←map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
  exact (le_max_right _ _).trans hh.le
noncomputable def graphCoeffDenPrimes (P : ℚ[X]) : Finset ℕ :=
  P.support.biUnion (fun i => (P.coeff i).den.factorization.support)
theorem graph_coeff_integral_outside_den (p : ℕ) [Fact (Nat.Prime p)] (P : ℚ[X])
    (hp : p∉graphCoeffDenPrimes P) :
    ∀ i,‖(P.map (Rat.castHom (PadicAlgCl p))).coeff i‖≤1 := by
  intro i
  rw [coeff_map]
  apply padic_rat_integral_outside_den
  by_cases hi : i∈P.support
  · intro h
    exact hp (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp
theorem graph_eval_integral {K : Type*} [NormedField K]
    (hna : IsNonarchimedean (norm : K → ℝ)) (P : K[X]) (a : K)
    (ha : ‖a‖≤1) (hp : ∀ i,‖P.coeff i‖≤1) : ‖P.eval a‖≤1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  suffices h : ∀ s : Finset ℕ,‖∑ i∈s,P.coeff i*a^i‖≤1 by exact h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (hna _ _).trans (max_le ?_ ih)
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans (hp i)
theorem graph_orbits_finitely_supported (g : ℕ) (r s U V U' V' : ℚ[X])
    (hr : r.Monic) (hs : s.Monic) [Nontrivial (AdjoinRoot r)]
    (hsep : ∀ a∈(r.map (Rat.castHom ℂ)).roots,∀ b∈(s.map (Rat.castHom ℂ)).roots,
      ((U.map (Rat.castHom ℂ)).eval a,(V.map (Rat.castHom ℂ)).eval a) ≠
        ((U'.map (Rat.castHom ℂ)).eval b,(V'.map (Rat.castHom ℂ)).eval b)) :
    ∃ S : Finset ℕ, ∀ p [Fact (Nat.Prime p)], p∉S →
      let e := Rat.castHom (PadicAlgCl p)
      ∀ a∈(r.map e).roots,∀ b∈(s.map e).roots,
        localProjectiveGraphDistance g ((U.map e).eval a) ((V.map e).eval a)
          ((U'.map e).eval b) ((V'.map e).eval b)=1 := by
  obtain ⟨τ,E,hE,hW⟩ := exists_graph_pair_ground_witness r s U V U' V' hr hs hsep
  let S := E.den.factorization.support ∪ E.num.natAbs.factorization.support ∪
    τ.den.factorization.support ∪ graphCoeffDenPrimes r ∪ graphCoeffDenPrimes s ∪
    graphCoeffDenPrimes U ∪ graphCoeffDenPrimes V ∪ graphCoeffDenPrimes U' ∪ graphCoeffDenPrimes V'
  refine ⟨S,?_⟩
  intro p _ hp e
  have hh := hp
  simp only [S,Finset.mem_union,not_or] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨⟨hd,hn⟩,ht⟩,hR⟩,hS⟩,hU⟩,hV⟩,hU'⟩,hV'⟩
  have hna := PadicAlgCl.isNonarchimedean p
  have hrootR := all_split_monic_roots_integral hna (r.map e) (hr.map e)
    (IsAlgClosed.splits _) (graph_coeff_integral_outside_den p r hR)
  have hrootS := all_split_monic_roots_integral hna (s.map e) (hs.map e)
    (IsAlgClosed.splits _) (graph_coeff_integral_outside_den p s hS)
  have hprod := hW _ e (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  have hUnit := padic_graph_witness_unit_outside_support p E hE hd hn
  change ‖e E‖=1 at hUnit
  rw [hprod] at hUnit
  exact graph_orbit_distances_one_of_unit hna g (r.map e).roots (s.map e).roots
    (U.map e).eval (V.map e).eval (U'.map e).eval (V'.map e).eval (e τ)
    (padic_rat_integral_outside_den p τ ht)
    (fun a ha => graph_eval_integral hna _ a (hrootR a ha) (graph_coeff_integral_outside_den p U hU))
    (fun a ha => graph_eval_integral hna _ a (hrootR a ha) (graph_coeff_integral_outside_den p V hV))
    (fun b hb => graph_eval_integral hna _ b (hrootS b hb) (graph_coeff_integral_outside_den p U' hU'))
    (fun b hb => graph_eval_integral hna _ b (hrootS b hb) (graph_coeff_integral_outside_den p V' hV'))
    hUnit
end DotFaltReciprocity
end

-- FaltActualGraphOrbitInfinitySupport
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
open DotFaltActualTensorJet
theorem infinity_graph_orbit_finitely_supported (g : ℕ) (r U V : ℚ[X]) (hr : r.Monic) :
    ∃ S : Finset ℕ, ∀ p [Fact (Nat.Prime p)], p∉S →
      let e := Rat.castHom (PadicAlgCl p)
      ∀ a∈(r.map e).roots, graphDistanceToInfinity g ((U.map e).eval a) ((V.map e).eval a)=1 := by
  let S := graphCoeffDenPrimes r ∪ graphCoeffDenPrimes U ∪ graphCoeffDenPrimes V
  refine ⟨S,?_⟩
  intro p _ hp e a ha
  have hh := hp
  simp only [S,Finset.mem_union,not_or] at hh
  obtain ⟨⟨hr',hU⟩,hV⟩ := hh
  have hna := PadicAlgCl.isNonarchimedean p
  have ha' := all_split_monic_roots_integral hna (r.map e) (hr.map e) (IsAlgClosed.splits _)
    (graph_coeff_integral_outside_den p r hr') a ha
  have hx := graph_eval_integral hna (U.map e) a ha' (graph_coeff_integral_outside_den p U hU)
  have hy := graph_eval_integral hna (V.map e) a ha' (graph_coeff_integral_outside_den p V hV)
  simp [graphDistanceToInfinity,max_eq_left hx,max_eq_left hy]
end DotFaltReciprocity
end

-- FaltActualSectionGraphFiniteSupport
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic
namespace DotFaltMumford
open DotFaltReciprocity DotFaltInvolution DotFaltActualTensorJet
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_pair_graph_finite_support (P Q : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (hQ : Prime Q)
    (hne : P≠Q) :
    ∃ S : Finset ℕ,∀ p [Fact (Nat.Prime p)],p∉S →
      ∀ a∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,
      ∀ b∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c Q,
        localProjectiveGraphDistance g a.1 a.2 b.1 b.2=1 := by
  let U := actualOrbitChart g c P hP
  let V := actualOrbitChart g c Q hQ
  let η := Rat.castHom ℂ
  let f : ℂ[X] := X^(2*g+1)+C (c:ℂ)
  let j := affineSplitBaseMap (K:=ℂ) g c (Fact.out : c≠0)
  obtain ⟨_,hUP,hU⟩ := U.orbit ℂ
  obtain ⟨_,hVQ,hV⟩ := V.orbit ℂ
  have hsep : ∀ a∈(U.r.map η).roots,∀ b∈(V.r.map η).roots,
      ((U.U.map η).eval a,(U.V.map η).eval a)≠((V.U.map η).eval b,(V.V.map η).eval b) := by
    intro a ha b hb he
    let z := ((U.U.map η).eval a,(U.V.map η).eval a)
    let w := ((V.U.map η).eval b,(V.V.map η).eval b)
    have hz : z∈chartRootPoints U.r U.U U.V := Multiset.mem_map.mpr ⟨a,ha,rfl⟩
    have hw : w∈chartRootPoints V.r V.U V.V := Multiset.mem_map.mpr ⟨b,hb,rfl⟩
    have he' : z=w := he
    have hzP := (hU z (hUP z hz)).mp hz
    have hwQ := (hV w (hVQ w hw)).mp hw
    change (contentPointIdeal f z.1 z.2).comap j=P at hzP
    change (contentPointIdeal f w.1 w.2).comap j=Q at hwQ
    rw [he'] at hzP
    exact hne (hzP.symm.trans hwQ)
  letI : Nontrivial (AdjoinRoot U.r) := (AdjoinRoot.nontrivial_iff_of_monic U.monic).mpr
    (by rw [degree_eq_natDegree U.monic.ne_zero]; exact_mod_cast U.deg_pos)
  obtain ⟨S,hS⟩ := graph_orbits_finitely_supported g U.r V.r U.U U.V V.U V.V U.monic V.monic hsep
  refine ⟨S,?_⟩
  intro p _ hp a ha b hb
  rw [actualClosedOrbitPoints_prime g c P hP] at ha
  rw [actualClosedOrbitPoints_prime g c Q hQ] at hb
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hb
  exact hS p hp i hi t ht
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_infinity_graph_finite_support (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) :
    ∃ S : Finset ℕ,∀ p [Fact (Nat.Prime p)],p∉S →
      ∀ a∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,graphDistanceToInfinity g a.1 a.2=1 := by
  let U := actualOrbitChart g c P hP
  obtain ⟨S,hS⟩ := infinity_graph_orbit_finitely_supported g U.r U.U U.V U.monic
  refine ⟨S,?_⟩
  intro p _ hp a ha
  rw [actualClosedOrbitPoints_prime g c P hP] at ha
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
  exact hS p hp z hz
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem multiset_sum_map_zero_of_each {X : Type*} (T : Multiset X) (F : X → ℝ)
    (h : ∀ x∈T,F x=0) : (T.map F).sum=0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,h a (by simp),
      ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)),add_zero]
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem source_prime_distinct_of_test_nonzero (w : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hw : w.elt∉P) (Q : Ideal (CurveAffineIntegers g c)) (hq : Q∈normalizedFactors w.ideal) : P≠Q := by
  intro he
  have hI : w.ideal≠⊥ := rational_full_section_ideal_ne_bot g c w.D w.A w.B w.hnD w.hnB
  have hd := Multiset.dvd_prod hq
  rw [Ideal.prod_normalizedFactors_eq_self hI] at hd
  have hi := Ideal.dvd_iff_le.mp hd
  apply hw
  rw [he]
  exact hi (Ideal.mem_span_singleton_self _)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem section_local_log_finite_support (w : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hP : Prime P) (hw : w.elt∉P) :
    ∃ S : Finset ℕ,∀ p [Fact (Nat.Prime p)],p∉S →
      ∀ a∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,w.localLog a.1 a.2=0 := by
  classical
  obtain ⟨SInf,hInfEq⟩ := actual_infinity_graph_finite_support P hP
  let T := (normalizedFactors w.ideal).toFinset
  have hset (Q : Ideal (CurveAffineIntegers g c)) (hq : Q∈T) : ∃ S : Finset ℕ,∀ p [Fact (Nat.Prime p)],p∉S →
      ∀ a∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c P,
      ∀ b∈actualClosedOrbitPoints (K:=PadicAlgCl p) g c Q,
        localProjectiveGraphDistance g a.1 a.2 b.1 b.2=1 := by
    have hq' : Q∈normalizedFactors w.ideal := Multiset.mem_toFinset.mp hq
    exact actual_pair_graph_finite_support P Q hP (prime_of_normalized_factor _ hq')
      (source_prime_distinct_of_test_nonzero w P hw Q hq')
  let S (Q : Ideal (CurveAffineIntegers g c)) : Finset ℕ := if hq : Q∈T then (hset Q hq).choose else ∅
  refine ⟨SInf∪T.biUnion S,?_⟩
  intro p _ hp a ha
  have hInf : p∉SInf := fun hh => hp (Finset.mem_union_left _ hh)
  unfold CappedRationalSection.localLog
  rw [hInfEq p hInf a ha,Real.log_one,mul_zero,add_zero]
  apply multiset_sum_map_zero_of_each
  intro Q hq
  have hqT : Q∈T := Multiset.mem_toFinset.mpr hq
  have hn : p∉(hset Q hqT).choose := by
    intro hh
    apply hp
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨Q,hqT,by simpa only [S,dif_pos hqT] using hh⟩
  apply multiset_sum_map_zero_of_each
  intro b hb
  rw [(hset Q hqT).choose_spec p hn a ha b hb,Real.log_one]
end DotFaltMumford
end

-- FaltSignedActualAdelicOrbitLog
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltGraphHomogenize DotFaltReciprocity DotFaltIncidence
variable {g k : ℕ} [Fact (Odd (2*g+1))] {c : ℚ} [Fact (c≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
local instance : IsDedekindDomain (CurveAffineIntegers g c) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def signedActualFiniteOrbitLog (w₁ w₀ : CappedRationalSection g k c)
    (p : ℕ) (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  if hp : Nat.Prime p then
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    signedActualOrbitLog (K:=PadicAlgCl p) w₁ w₀ P
  else 0
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem signedActualFiniteOrbitLog_at_prime (w₁ w₀ : CappedRationalSection g k c)
    (p : ℕ) [Fact (Nat.Prime p)] (P : Ideal (CurveAffineIntegers g c)) :
    signedActualFiniteOrbitLog w₁ w₀ p P=signedActualOrbitLog (K:=PadicAlgCl p) w₁ w₀ P := by
  simp only [signedActualFiniteOrbitLog,dif_pos (Fact.out : Nat.Prime p)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
noncomputable def signedActualAdelicOrbitLog (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) : ℝ :=
  signedActualOrbitLog (K:=ℂ) w₁ w₀ P + ∑ᶠ p : ℕ, signedActualFiniteOrbitLog w₁ w₀ p P
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem signed_actual_finite_support (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (hp : Prime P) (h₁ : w₁.elt∉P) (h₀ : w₀.elt∉P) :
    ∃ S : Finset ℕ, Function.support (fun p => signedActualFiniteOrbitLog w₁ w₀ p P) ⊆ ↑S := by
  obtain ⟨S₁,hS₁⟩ := section_local_log_finite_support w₁ P hp h₁
  obtain ⟨S₀,hS₀⟩ := section_local_log_finite_support w₀ P hp h₀
  refine ⟨S₁∪S₀,?_⟩
  intro p hP
  by_contra hh
  have h₁' : p∉S₁ := fun h => hh (Finset.mem_union_left _ h)
  have h₀' : p∉S₀ := fun h => hh (Finset.mem_union_right _ h)
  apply hP
  change signedActualFiniteOrbitLog w₁ w₀ p P=0
  by_cases hp' : Nat.Prime p
  · letI : Fact (Nat.Prime p) := ⟨hp'⟩
    rw [signedActualFiniteOrbitLog_at_prime]
    unfold signedActualOrbitLog
    exact multiset_sum_map_zero_of_each _ _ (by
      intro z hz
      simp only [hS₁ p h₁' z hz,hS₀ p h₀' z hz,neg_zero,add_zero])
  · simp only [signedActualFiniteOrbitLog,dif_neg hp']
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem signed_actual_adelic_orbit_sum_eq_of_support (w₁ w₀ : CappedRationalSection g k c)
    (P : Ideal (CurveAffineIntegers g c)) (S : Finset ℕ)
    (hS : Function.support (fun p => signedActualFiniteOrbitLog w₁ w₀ p P)⊆↑S) :
    signedActualAdelicOrbitLog w₁ w₀ P =
      signedActualOrbitLog (K:=ℂ) w₁ w₀ P + ∑ p∈S,signedActualFiniteOrbitLog w₁ w₀ p P := by
  rw [signedActualAdelicOrbitLog,finsum_eq_sum_of_support_subset _ hS]
end DotFaltMumford
end
