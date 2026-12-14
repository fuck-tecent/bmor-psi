import Mathlib
import Conjectures.Erdos.Ea14PrimaryBasis

namespace EAOrbit

abbrev V (m : ℕ) := Fin 2 → ZMod m

def Transitive (m : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (f h : V m →+ A),
    Function.Surjective f → Function.Surjective h → ∃ e : V m ≃+ V m, ∀ x, f (e x) = h x

private lemma killed (m : ℕ) (x : V m) : (m : ℤ) • x = 0 := by
  rw [natCast_zsmul]
  ext i
  simp [nsmul_eq_mul]

private lemma leftLift {a b : ℕ} (hab : a.Coprime b) {A : Type} [AddCommGroup A]
    (f h : V a × V b →+ A) (hf : Function.Surjective f) (x : V a) :
    ∃ y, f (y,0) = h (x,0) := by
  obtain ⟨u,v,hbez⟩ := hab.isCoprime
  obtain ⟨⟨y,z⟩,hy⟩ := hf (h (x,0))
  have ha : (v * (b : ℤ)) • x = x := by
    have hx := congrArg (fun t : ℤ => t • x) hbez
    simpa only [add_smul, mul_smul, killed, smul_zero, zero_add, one_smul] using hx
  have hb : (v * (b : ℤ)) • z = 0 := by rw [mul_smul, killed, smul_zero]
  refine ⟨(v * (b : ℤ)) • y, ?_⟩
  have hh := congrArg (fun t : A => (v * (b : ℤ)) • t) hy
  change (v * (b : ℤ)) • f (y,z) = (v * (b : ℤ)) • h (x,0) at hh
  rw [← map_zsmul, ← map_zsmul] at hh
  change f (_, (v * (b : ℤ)) • z) = h ((v * (b : ℤ)) • x, (v * (b : ℤ)) • (0 : V b)) at hh
  rwa [ha, hb, smul_zero] at hh

private lemma component {a b : ℕ} (hab : a.Coprime b) (ha : Transitive a)
    {A : Type} [AddCommGroup A] [Finite A]
    (f h : V a × V b →+ A) (hf : Function.Surjective f) (hh : Function.Surjective h) :
    ∃ e : V a ≃+ V a, ∀ x, f (e x,0) = h (x,0) := by
  let F := f.comp (AddMonoidHom.inl (V a) (V b))
  let H := (h.comp (AddMonoidHom.inl (V a) (V b))).codRestrict F.range
    (fun x => AddMonoidHom.mem_range.mpr (leftLift hab f h hf x))
  have hs : Function.Surjective H := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := AddMonoidHom.mem_range.mp hy
    obtain ⟨z,hz⟩ := leftLift hab h f hh x
    exact ⟨z, Subtype.ext hz⟩
  obtain ⟨e,he⟩ := ha F.range F.rangeRestrict H F.rangeRestrict_surjective hs
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

private def splitV {a b : ℕ} (hab : a.Coprime b) : V (a*b) ≃+ V a × V b where
  toFun x := (fun i => (ZMod.chineseRemainder hab (x i)).1,
    fun i => (ZMod.chineseRemainder hab (x i)).2)
  invFun y i := (ZMod.chineseRemainder hab).symm (y.1 i, y.2 i)
  left_inv x := by funext i; simp
  right_inv y := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma combine {a b : ℕ} (hab : a.Coprime b) (ha : Transitive a)
    (hb : Transitive b) : Transitive (a*b) := by
  intro A _ _ f h hf hh
  let E := splitV hab
  let F := f.comp E.symm.toAddMonoidHom
  let H := h.comp E.symm.toAddMonoidHom
  have hF : Function.Surjective F := hf.comp E.symm.surjective
  have hH : Function.Surjective H := hh.comp E.symm.surjective
  obtain ⟨u,hu⟩ := component hab ha F H hF hH
  let S : V b × V a ≃+ V a × V b := AddEquiv.prodComm
  obtain ⟨v,hv⟩ := component hab.symm hb (F.comp S.toAddMonoidHom)
    (H.comp S.toAddMonoidHom) (hF.comp S.surjective) (hH.comp S.surjective)
  change ∀ y, F (0,v y) = H (0,y) at hv
  refine ⟨(E.trans (u.prodCongr v)).trans E.symm, fun x => ?_⟩
  change F (u (E x).1,v (E x).2) = h x
  have hx : H (E x) = h x := congrArg h (E.symm_apply_apply x)
  refine Eq.trans ?_ hx
  have eq := congrArg₂ (· + ·) (hu (E x).1) (hv (E x).2)
  simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using eq

end EAOrbit

open EAOrbit in
theorem Conjectures.Erdos.Ea14SourceOrbit : (
by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    ∀ (M : ℕ) [NeZero M],
    let V := Fin 2 → ZMod M
    ∀ (r : ℕ) (f h : V →+ A), Function.Surjective f → Function.Surjective h →
    ∀ b c : Fin r → A, ∃ (g : V ≃+ V) (v : Fin r → V),
      (∀ x, f (g.symm x) = h x) ∧ (∀ i, b i + f (g.symm (v i)) = c i)
) := by
  intro A _ _ M hM V' r f h hf hh b c
  have main : ∀ m : ℕ, m ≠ 0 → EAOrbit.Transitive m := by
    refine Nat.recOnPosPrimePosCoprime (motive := fun m => m ≠ 0 → EAOrbit.Transitive m)
      ?_ ?_ ?_ ?_
    · intro p n hp hn _ D _ _ f' h' hf' hh'
      let : Fact p.Prime := ⟨hp⟩
      exact Conjectures.Erdos.Ea14PrimaryBasis D p n hn f' h' hf' hh'
    · intro h0
      exact (h0 rfl).elim
    · intro _ D _ _ f' h' _ _
      refine ⟨AddEquiv.refl _, fun x => ?_⟩
      rw [Subsingleton.elim x 0]
      simp
    · intro a b ha hb hab ia ib _
      exact EAOrbit.combine hab (ia (by omega)) (ib (by omega))
  obtain ⟨e,he⟩ := main M (NeZero.ne M) A f h hf hh
  choose v hv using fun i => hh (c i - b i)
  refine ⟨e.symm, v, he, fun i => ?_⟩
  change b i + f (e (v i)) = c i
  rw [he, hv]
  abel

