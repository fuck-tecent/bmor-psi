import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctCurve
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace Goldbach.Octic

open Filter MvPolynomial OAI.NumberTheory.Vojta.Unbounded.Four

variable (u : Ultrafilter ℕ)

abbrev Ultra := Germ u.toFilter K

local instance : Algebra K (Ultra u) :=
  ((Germ.coeRingHom u.toFilter).comp (algebraMap K (ℕ → K))).toAlgebra

def liftSeq : (ℕ → K) →ₐ[K] Ultra u where
  toRingHom := Germ.coeRingHom u.toFilter
  commutes' _ := rfl

lemma lift_zero (f : ℕ → K) : liftSeq u f = 0 ↔ ∀ᶠ n in u.toFilter, f n = 0 :=
  Germ.coe_eq (g := fun _ => (0:K))

lemma lift_poly {ι : Type} (f : ι → ℕ → K) (p : MvPolynomial ι K) :
    aeval (fun i => liftSeq u (f i)) p = 0 ↔ ∀ᶠ n in u.toFilter, eval (fun i => f i n) p = 0 := by
  rw [← comp_aeval_apply, lift_zero]
  have he (n : ℕ) :
      aeval f p n = eval (fun i => f i n) p := by
    let j : (ℕ → K) →ₐ[K] K := Pi.evalAlgHom K (fun _ => K) n
    rw [← aeval_eq_eval]
    exact comp_aeval_apply f j p
  simp only [he]

variable {F : Type} [Field F] [Algebra K F]

theorem points [IsCurve F] [PlaceTheory] (f : Fin 4 → ℕ → K) (x : Fin 4 → F)
    (j : F →ₐ[K] Ultra u) (hj : ∀ i, j (x i) = liftSeq u (f i)) :
    ∀ᶠ n in u.toFilter, ∃ P : Place F, P.res ∘ x = fun i => f i n := by
  let e : MvPolynomial (Fin 4) K →ₐ[K] F := aeval x
  let I := RingHom.ker e
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  have good : ∀ᶠ n in u.toFilter, ∀ p ∈ s, eval (fun i => f i n) p = 0 := by
    refine (eventually_all_finset s).mpr fun p hp => (lift_poly u f p).mp ?_
    have h : p ∈ I := hs ▸ Ideal.subset_span (show p ∈ (s : Set _) from hp)
    have z : aeval x p = 0 := h
    have := congrArg j z
    rwa [comp_aeval_apply, funext hj, map_zero] at this
  filter_upwards [good] with n hn
  let ev : MvPolynomial (Fin 4) K →ₐ[K] K := aeval (fun i => f i n)
  have le : I ≤ RingHom.ker ev := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro p hp
    change aeval (fun i => f i n) p = 0
    rw [aeval_eq_eval]
    exact hn p hp
  let g := Ideal.Quotient.liftₐ I ev (fun _ h => le h)
  obtain ⟨P, hP⟩ := exists_extends (Ideal.kerLiftAlg e) (Ideal.kerLiftAlg_injective e) g
  refine ⟨P, funext fun i => ?_⟩
  have eq := (hP (Ideal.Quotient.mk I (X i))).2
  rw [Ideal.kerLiftAlg_mk] at eq
  change P.res (aeval x (X i)) = aeval (fun i => f i n) (X i) at eq
  rwa [aeval_X, aeval_X] at eq

structure Shape (m : ℕ) (x y z : F) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  nx : x^m ≠ 1
  ny : y^m ≠ 1
  nz : z^m ≠ 1
  eq : x^m + y^m + z^m = 1

lemma element {f : ℕ → K} {x : F} (j : F →ₐ[K] Ultra u)
    (e : j x = liftSeq u f) {m : ℕ}
    (h : ∀ᶠ n in u.toFilter, f n ≠ 0 ∧ (f n)^m ≠ 1) : x ≠ 0 ∧ x^m ≠ 1 := by
  constructor
  · intro z
    have he : liftSeq u f = 0 := by rw [← e,z,map_zero]
    obtain ⟨n,hn,t⟩ := (h.and ((lift_zero _ _).mp he)).exists
    exact hn.1 t
  · intro z
    have he : liftSeq u (f^m-1) = 0 := by
      rw [map_sub, map_pow, ← e, ← map_pow, z, map_one, map_one, sub_self]
    obtain ⟨n,hn,t⟩ := (h.and ((lift_zero _ _).mp he)).exists
    exact hn.2 (sub_eq_zero.mp t)

lemma lift_shape {f g l : ℕ → K} {x y z : F} (j : F →ₐ[K] Ultra u)
    (ex : j x = liftSeq u f) (ey : j y = liftSeq u g) (ez : j z = liftSeq u l)
    {m : ℕ} (h : ∀ᶠ n in u.toFilter, Shape m (f n) (g n) (l n)) :
    Shape m x y z := by
  obtain ⟨hx, nx⟩ := element u j ex (m := m) (h.mono fun _ H => ⟨H.hx,H.nx⟩)
  obtain ⟨hy, ny⟩ := element u j ey (m := m) (h.mono fun _ H => ⟨H.hy,H.ny⟩)
  obtain ⟨hz, nz⟩ := element u j ez (m := m) (h.mono fun _ H => ⟨H.hz,H.nz⟩)
  refine ⟨hx,hy,hz,nx,ny,nz,?_⟩
  have eq := (lift_zero u (f^m+g^m+l^m-1)).mpr (h.mono fun n H => sub_eq_zero.mpr H.eq)
  rw [map_sub,map_add,map_add,map_pow,map_pow,map_pow,← ex,← ey,← ez,
      ← map_pow,← map_pow,← map_pow,← map_add,← map_add,map_one,sub_eq_zero] at eq
  exact j.injective (eq.trans (map_one j).symm)

lemma lift_relation {f g : ℕ → K} {x y : F} (j : F →ₐ[K] Ultra u)
    (ex : j x = liftSeq u f) (ey : j y = liftSeq u g)
    (m : ℕ) (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0)
    (h : ∀ᶠ n in u.toFilter, eval ![-(f n ^ m),-(g n ^ m)] p = 0) :
    ¬ AlgebraicIndependent K ![-(x^m),-(y^m)] := by
  intro ai
  apply hp
  apply algebraicIndependent_iff_injective_aeval.mp ai
  rw [map_zero]
  apply j.injective
  change j (aeval ![-(x^m),-(y^m)] p) = j 0
  rw [comp_aeval_apply, map_zero]
  let v : Fin 2 → ℕ → K := ![-(f^m),-(g^m)]
  have hj : (fun i => j (![-(x^m),-(y^m)] i)) = fun i => liftSeq u (v i) := by
    funext i; fin_cases i <;> simp [v,ex,ey]
  rw [hj, lift_poly]
  filter_upwards [h] with n hn
  have e : (fun i => v i n) = ![-(f n ^ m),-(g n ^ m)] := by
    funext i; fin_cases i <;> rfl
  rwa [e]

lemma nc_seq {f : ℕ → K} {x : F} (j : F →ₐ[K] Ultra u) (ex : j x = liftSeq u f)
    (c : ¬Nonconstant x) : ∃ a, ∀ᶠ n in u.toFilter, f n = a := by
  obtain ⟨a,rfl⟩ := not_nonconstant_iff.mp c
  rw [j.commutes] at ex
  exact ⟨a, Germ.coe_eq.mp (show (f : Germ u.toFilter K) = (fun _ : ℕ => a) from ex.symm)⟩

open IntermediateField in
theorem on_curve [PlaceTheory] (f g l : ℕ → K) {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ n in u.toFilter, Shape m (f n) (g n) (l n))
    (nc : ∀ a b c : K, ¬ ∀ᶠ n in u.toFilter, f n = a ∧ g n = b ∧ l n = c)
    (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0)
    (rel : ∀ᶠ n in u.toFilter, eval ![-(f n ^ m),-(g n ^ m)] p = 0)
    (claim : ∀ (L : Type) [Field L] [Algebra K L] [IsCurve L] (x y z : L),
      Shape m x y z → (Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) →
      adjoin K (Set.range ![1,x,y,z]) = ⊤ →
      (∀ᶠ n in u.toFilter, ∃ P : Place L, P.res ∘ ![1,x,y,z] = ![1,f n,g n,l n]) → False) :
    False := by
  let a : Fin 4 → Ultra u := ![1,liftSeq u f,liftSeq u g,liftSeq u l]
  let L := adjoin K (Set.range a)
  let r (i : Fin 4) : L := ⟨a i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let x := r 1
  let y := r 2
  let z := r 3
  have ex : L.val x = liftSeq u f := rfl
  have ey : L.val y = liftSeq u g := rfl
  have ez : L.val z = liftSeq u l := rfl
  have gen : adjoin K (Set.range ![1,x,y,z]) = ⊤ := by
    apply lift_injective L
    rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    have e : (Subtype.val : L → Ultra u) ∘ ![1,x,y,z] = a := by
      funext i; fin_cases i <;> rfl
    rw [e]
  have n : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z := by
    by_contra! hn
    obtain ⟨A,ha⟩ := nc_seq u L.val ex hn.1
    obtain ⟨B,hb⟩ := nc_seq u L.val ey hn.2.1
    obtain ⟨C,hc⟩ := nc_seq u L.val ez hn.2.2
    exact nc A B C (ha.and (hb.and hc))
  have shape := lift_shape u L.val ex ey ez h
  have dep := lift_relation u L.val ex ey m p hp rel
  have : IsCurve L := is_curve hm shape.eq dep n gen
  apply claim L x y z shape n gen
  have pts := points u ![1,f,g,l] ![1,x,y,z] L.val (by intro i; fin_cases i <;> rfl)
  filter_upwards [pts] with n hn
  obtain ⟨P,hP⟩ := hn
  refine ⟨P,hP.trans ?_⟩
  funext i; fin_cases i <;> rfl

end Goldbach.Octic
