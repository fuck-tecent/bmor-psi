import Mathlib


namespace MordellIndex

open Polynomial

def thueStatement : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → f.natDegree ≥ 3 → ∀ m : ℤ, m ≠ 0 →
    Set.Finite {xy : ℤ × ℤ |
      ∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i * xy.1 ^ i * xy.2 ^ (f.natDegree - i) = m}

def cubic {R : Type*} [CommRing R] (a b c d x y : R) : R :=
  a*x^3+b*x^2*y+c*x*y^2+d*y^3

private noncomputable def monicCubic (a b c d : ℤ) : Polynomial ℤ :=
  X^3 + C b * X^2 + C (a*c) * X + C (a^2*d)

private theorem monicCubic_monic (a b c d : ℤ) : (monicCubic a b c d).Monic := by
  unfold monicCubic
  monicity!

private theorem monicCubic_degree (a b c d : ℤ) : (monicCubic a b c d).natDegree = 3 := by
  unfold monicCubic
  compute_degree!

private theorem monicCubic_hom (a b c d x y : ℤ) :
    (∑ i ∈ Finset.range ((monicCubic a b c d).natDegree + 1),
      (monicCubic a b c d).coeff i * x^i * y^((monicCubic a b c d).natDegree-i)) =
       cubic 1 b (a*c) (a^2*d) x y := by
  rw [monicCubic_degree]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, monicCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, cubic]
  norm_num
  <;> ring

theorem finite_cubic_fiber (hThue : thueStatement) (a b c d m : ℤ)
    (hnz : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → cubic a b c d x y ≠ 0)
    (hm : m ≠ 0) :
    Set.Finite {xy : ℤ × ℤ | cubic a b c d xy.1 xy.2 = m} := by
  have ha : a ≠ 0 := by simpa [cubic] using hnz 1 0 (Or.inl one_ne_zero)
  let G := monicCubic a b c d
  have hdG : G.natDegree = 3 := monicCubic_degree ..
  have hG : Irreducible G := by
    apply ((monicCubic_monic a b c d).irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [monicCubic_degree]; decide) (by rw [monicCubic_degree])).mpr
    apply Multiset.eq_zero_of_forall_notMem
    intro z hz
    have hz' := (mem_roots (monicCubic_monic a b c d).ne_zero).mp hz
    have he : cubic 1 b (a*c) (a^2*d) z 1 = 0 := by
      simpa [Polynomial.IsRoot, monicCubic, cubic] using hz'
    refine (hnz z a (Or.inr ha)) ?_
    unfold cubic at he ⊢
    linear_combination a * he
  have hfin := hThue G hG (by omega) (a^2*m) (mul_ne_zero (pow_ne_zero 2 ha) hm)
  refine (hfin.image (fun v : ℤ × ℤ => (v.1/a,v.2))).subset ?_
  rintro ⟨x,y⟩ hxy
  change cubic a b c d x y = m at hxy
  refine ⟨(a*x,y), ?_, ?_⟩
  · change (∑ i ∈ Finset.range (G.natDegree + 1),
      G.coeff i * (a*x)^i * y^(G.natDegree-i)) = a^2*m
    rw [show G = monicCubic a b c d from rfl, monicCubic_hom, ←hxy]
    unfold cubic
    ring
  · simp [ha]

end MordellIndex

open NumberField Module

namespace MordellIndex

noncomputable def index {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin 3) ℤ (𝓞 K)) (z : 𝓞 K) : ℤ :=
  (b.toMatrix (fun i : Fin 3 => z ^ (i : ℕ))).det

private def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
  u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0

private noncomputable def tri {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin 3) ℤ (𝓞 K)) (u v w : 𝓞 K) : ℤ :=
  det3 (b.repr u) (b.repr v) (b.repr w)

private theorem index_eq {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin 3) ℤ (𝓞 K)) (z : 𝓞 K) : index b z = tri b 1 z (z*z) := by
  simp [index, tri, det3, Matrix.det_fin_three, Basis.toMatrix_apply, pow_two]
  <;> ring

theorem index_shift {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin 3) ℤ (𝓞 K)) (z : 𝓞 K) (a t : ℤ) :
    index b (a • z + t • 1) = a^3 * index b z := by
  simp only [index_eq, tri, det3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]
  ring

theorem index_binary {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin 3) ℤ (𝓞 K)) (u v : 𝓞 K) :
    ∃ a b' c d : ℤ, ∀ x y : ℤ, index b (x • u + y • v) =
       a*x^3+b'*x^2*y+c*x*y^2+d*y^3 := by
  refine ⟨tri b 1 u (u*u), 2 * tri b 1 u (u*v) + tri b 1 v (u*u),
    tri b 1 u (v*v) + 2 * tri b 1 v (u*v), tri b 1 v (v*v), ?_⟩
  intro x y
  simp only [index_eq, tri, det3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm v u,
    smul_smul, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end MordellIndex

open NumberField Module IntermediateField

namespace MordellIndex

private theorem integral_mem_bot {K : Type*} [Field K] [NumberField K] (u : 𝓞 K)
    (hu : (u : K) ∈ (⊥ : IntermediateField ℚ K)) :
    ∃ n : ℤ, u = n • (1 : 𝓞 K) := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hu
  have hqz : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := K)).mp (hq.symm ▸ u.2)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqz
  refine ⟨n, RingOfIntegers.ext ?_⟩
  calc
    (u : K) = algebraMap ℚ K q := hq.symm
    _ = algebraMap ℚ K (algebraMap ℤ ℚ n) := congrArg _ hn.symm
    _ = _ := by simp [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap]

theorem index_ne_zero_of_not_integer {K : Type*} [Field K] [NumberField K]
    (hd : finrank ℚ K = 3) (b : Basis (Fin 3) ℤ (𝓞 K)) (u : 𝓞 K)
    (h : ¬∃ n : ℤ, u = n • (1 : 𝓞 K)) : index b u ≠ 0 := by
  have hnon : (u : K) ∉ (⊥ : IntermediateField ℚ K) := fun hn => h (integral_mem_bot u hn)
  have hi := IsIntegral.of_finite ℚ (u : K)
  have hdiv := minpoly.degree_dvd hi
  rw [hd] at hdiv
  have hdeg : (minpoly ℚ (u : K)).natDegree = 3 := by
    obtain h1|h3 := Nat.prime_three.eq_one_or_self_of_dvd _ hdiv
    · exact False.elim (hnon (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp
        ((IntermediateField.adjoin.finrank hi).trans h1)))
    · exact h3
  have hQ : LinearIndependent ℚ (fun i : Fin 3 => (u : K)^(i:ℕ)) := by
    let e : Fin 3 → Fin (minpoly ℚ (u:K)).natDegree := fun i => ⟨i.1, by rw [hdeg]; exact i.2⟩
    exact (linearIndependent_pow (K := ℚ) (u:K)).comp e (fun a b hab => Fin.ext (congrArg (fun k : Fin (minpoly ℚ (u:K)).natDegree => k.val) hab))
  have hZ : LinearIndependent ℤ (fun i : Fin 3 => u^(i:ℕ)) := by
    apply LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, map_pow,
      IsScalarTower.coe_toAlgHom'] using hQ.restrict_scalars' ℤ
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  exact hZ.map_injOn b.equivFun.toLinearMap b.equivFun.injective.injOn

theorem index_plane_nonzero {K : Type*} [Field K] [NumberField K] (hd : finrank ℚ K = 3)
    (b : Basis (Fin 3) ℤ (𝓞 K)) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (ha : b.repr 1 i ≠ 0) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    index b (x • b j + y • b k) ≠ 0 := by
  apply index_ne_zero_of_not_integer hd
  rintro ⟨n, hn⟩
  have co (l : Fin 3) := congrArg (fun z : 𝓞 K => b.repr z l) hn
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at co
  have hni : n=0 := by
    have hzero : 0=n*(b.repr 1 i) := by
      simpa [Basis.repr_self, Finsupp.single_apply, hij.symm, hik.symm] using co i
    exact (mul_eq_zero.mp hzero.symm).resolve_right ha
  subst n
  have hx : x = 0 := by simpa [Basis.repr_self, Finsupp.single_apply, hjk.symm] using co j
  have hy : y = 0 := by simpa [Basis.repr_self, Finsupp.single_apply, hjk] using co k
  exact hxy.elim (· hx) (· hy)

end MordellIndex

open NumberField Module

namespace MordellIndex

theorem finite_index_bounded {K : Type*} [Field K] [NumberField K]
    (hThue : thueStatement) (hd : finrank ℚ K = 3) (b : Basis (Fin 3) ℤ (𝓞 K)) (B : ℤ) :
    Set.Finite {u : 𝓞 K | Algebra.trace ℚ K (u:K) = 0 ∧ index b u ≠ 0 ∧ |index b u| ≤ B} := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, b.repr 1 i ≠ 0 := by
    by_contra! hn
    have hz : b.repr (1 : 𝓞 K) = 0 := Finsupp.ext hn
    exact one_ne_zero (b.repr.map_eq_zero_iff.mp hz)
  obtain ⟨j,k,hij,hik,hjk,hcover⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ v : Fin 3, v=i ∨ v=j ∨ v=k := by
    fin_cases i
    · exact ⟨1,2, by decide⟩
    · exact ⟨0,2, by decide⟩
    · exact ⟨0,1, by decide⟩
  let a := b.repr 1 i
  let t (u : 𝓞 K) := b.repr u i
  let g (u : 𝓞 K) := a • u + (-t u) • (1 : 𝓞 K)
  let uv (u : 𝓞 K) := (b.repr (g u) j, b.repr (g u) k)
  have gi (u : 𝓞 K) : b.repr (g u) i = 0 := by
    simp only [g, t, a, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have gdec (u : 𝓞 K) : g u = (uv u).1 • b j + (uv u).2 • b k := by
    apply b.repr.injective
    ext l
    rcases hcover l with rfl|rfl|rfl
    · simp only [gi, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
        Finsupp.single_apply, if_neg hij.symm, if_neg hik.symm, smul_zero, add_zero]
    · simp only [uv, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
        Finsupp.single_apply, ite_true, if_neg hjk.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [uv, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
        Finsupp.single_apply, ite_true, if_neg hjk, smul_eq_mul, mul_one, mul_zero, zero_add]
  have tr (u : 𝓞 K) (hu : Algebra.trace ℚ K (u:K) = 0) :
      Algebra.trace ℚ K (g u : K) = -(t u : ℚ)*3 := by
    let ι := (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
    change Algebra.trace ℚ K (ι (a • u + (-t u) • 1)) = _
    rw [map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
    change a • Algebra.trace ℚ K (u:K) + (-t u) • Algebra.trace ℚ K 1 = _
    have hTone : Algebra.trace ℚ K 1 = 3 := by
      simpa [hd] using Algebra.trace_algebraMap (S := K) (1 : ℚ)
    simp [hu, hTone, zsmul_eq_mul]
  obtain ⟨A,C,D,E,hform⟩ := index_binary b (b j) (b k)
  have hform' (x y : ℤ) : index b (x • b j + y • b k) = cubic A C D E x y := hform x y
  have hnon (x y : ℤ) (hn : x ≠ 0 ∨ y ≠ 0) : cubic A C D E x y ≠ 0 := by
    rw [←hform']
    exact index_plane_nonzero hd b i j k hij hik hjk hi x y hn
  let J : Set ℤ := (Set.Icc (-B) B) \ {0}
  let fiber (m : ℤ) : Set (ℤ × ℤ) := {v | cubic A C D E v.1 v.2 = a^3*m}
  have hfin : (⋃ m ∈ J, fiber m).Finite :=
    ((Set.finite_Icc (-B) B).diff).biUnion fun m hm =>
      finite_cubic_fiber hThue A C D E (a^3*m) hnon (mul_ne_zero (pow_ne_zero 3 hi) hm.2)
  apply Set.Finite.of_finite_image (f := uv) (hfin.subset ?_) ?_
  · rintro v ⟨u,hu,rfl⟩
    obtain ⟨htrace,hm,hB⟩ := hu
    refine Set.mem_iUnion.mpr ⟨index b u, Set.mem_iUnion.mpr ⟨⟨abs_le.mp hB, hm⟩,?_⟩⟩
    change cubic A C D E (uv u).1 (uv u).2 = _
    rw [←hform',←gdec]
    exact index_shift b u a (-t u)
  · intro u hu v hv h
    have hg : g u = g v := by rw [gdec u,gdec v,h]
    have ht : t u = t v := by
      have eq := congrArg (fun w : 𝓞 K => Algebra.trace ℚ K (w:K)) hg
      change Algebra.trace ℚ K (g u : K) = Algebra.trace ℚ K (g v : K) at eq
      rw [tr u hu.1, tr v hv.1] at eq
      exact_mod_cast (show (t u:ℚ)=(t v:ℚ) by linarith)
    change a • u + (-t u) • 1 = a • v + (-t v) • 1 at hg
    rw [ht, add_left_inj] at hg
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hi : (a : 𝓞 K) ≠ 0) (by simpa only [zsmul_eq_mul] using hg)

end MordellIndex