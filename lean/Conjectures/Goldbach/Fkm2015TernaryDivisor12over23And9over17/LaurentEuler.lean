import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentMoment
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchOrbit

/-!
Frobenius on a parameter and a tuple of three-dimensional tori.
The fixed-point and logarithmic derivative argument is adapted from
FriedlanderIwaniec1985Tau3Ap58over115/BirchEuler.lean (Apache-2.0).
We use the public integral Euler factors in Dwork.Birch.Orbit.
-/

noncomputable section
open scoped Classical
open Function
namespace Dwork.FKM.LaurentMoment

section Fiber

variable {A B C D : Type*}

private structure FixedRange (i : A → B) (σ : B → B) : Prop where
  inj : Injective i
  fix : ∀ y, σ y = y ↔ ∃ x, i x = y

private theorem FixedRange.prod {i : A → B} {j : C → D} {σ : B → B} {τ : D → D}
    (hi : FixedRange i σ) (hj : FixedRange j τ) :
    FixedRange (Prod.map i j) (Prod.map σ τ) where
  inj := fun x y h => Prod.ext (hi.inj (congr_arg Prod.fst h)) (hj.inj (congr_arg Prod.snd h))
  fix := by
    rintro ⟨x,y⟩
    simp only [Prod.map_apply, Prod.mk.injEq, hi.fix, hj.fix]
    exact ⟨fun ⟨⟨a, ha⟩,⟨b, hb⟩⟩ => ⟨(a,b),Prod.ext ha hb⟩,
      fun ⟨⟨a,b⟩,h⟩ => ⟨⟨a, congr_arg Prod.fst h⟩,⟨b, congr_arg Prod.snd h⟩⟩⟩

private theorem FixedRange.pi (T : Type*) {i : A → B} {σ : B → B}
    (hi : FixedRange i σ) :
    FixedRange (fun x : T → A => fun t => i (x t))
      (fun y : T → B => fun t => σ (y t)) where
  inj := fun _ _ h => funext fun t => hi.inj (congr_fun h t)
  fix y := by
    constructor
    · intro h
      choose f hf using fun t => (hi.fix (y t)).mp (congr_fun h t)
      exact ⟨f, funext hf⟩
    · rintro ⟨x,rfl⟩
      exact funext fun t => (hi.fix _).mpr ⟨x t,rfl⟩

end Fiber

section Map
variable {K L : Type*} [Field K] [Field L] {k : ℕ}

private def uMap (i : K →+* L) := Units.map i.toMonoidHom

private def mapAtom (i : K →+* L) : Atom K → Atom L :=
  Prod.map (uMap i) (Prod.map (uMap i) (uMap i))

private def mapPt (i : K →+* L) : Pt K k → Pt L k :=
  Prod.map (uMap i) (fun f j => mapAtom i (f j))

private theorem FixedRange.units {i : K →+* L} {σ : L →+* L}
    (hi : FixedRange i σ) : FixedRange (uMap i) (uMap σ) where
  inj := fun _ _ h => Units.ext (hi.inj (congr_arg Units.val h))
  fix y := by
    rw [← Units.val_inj]
    change σ (y : L) = y ↔ _
    rw [hi.fix]
    constructor
    · rintro ⟨x,hx⟩
      have hx0 : x ≠ 0 := by
        intro e
        rw [e, map_zero] at hx
        exact y.ne_zero hx.symm
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩

private theorem FixedRange.pt {i : K →+* L} {σ : L →+* L}
    (hi : FixedRange i σ) : FixedRange (mapPt (k := k) i) (mapPt σ) := by
  have hu := hi.units

  exact hu.prod ((hu.prod (hu.prod hu)).pi _)

private theorem total_map (i : K →+* L) (r s : ℕ) (a b c : K) (x : Pt K k) :
    total r s (i a) (i b) (i c) (mapPt i x) = i (total r s a b c x) := by
  unfold total
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phase, map_div₀, map_mul, map_add, map_pow]
  rfl

private theorem mapPt_id (x : Pt K k) : mapPt (RingHom.id K) x = x := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext i
    rfl

private theorem mapPt_comp {M : Type*} [Field M] (j : L →+* M) (i : K →+* L)
    (x : Pt K k) : mapPt (j.comp i) x = mapPt j (mapPt i x) := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext t
    rfl

end Map

section Frobenius

variable {p k r : ℕ} [Fact p.Prime]

private abbrev Bar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

private def act (p k : ℕ) [Fact p.Prime] : Pt (Bar p) k → Pt (Bar p) k :=
  mapPt (frobenius (Bar p) p)

private def incl (p k r : ℕ) [Fact p.Prime] : Pt (FqSubfield p 1 r) k → Pt (Bar p) k :=
  mapPt (FqSubfield p 1 r).subtype

private theorem act_iter (p k r : ℕ) [Fact p.Prime] :
    (act p k)^[r] = mapPt (iterateFrobenius (Bar p) p r) := by
  induction r with
  | zero =>
    rw [iterateFrobenius_zero]
    exact funext fun x => (mapPt_id x).symm
  | succ m ih =>
    ext1 x
    rw [iterate_succ_apply, ih, iterateFrobenius_add, iterateFrobenius_one, mapPt_comp]
    rfl

private theorem incl_fixed (hr : 1 ≤ r) :
    FixedRange (incl p k r) ((act p k)^[r]) := by
  rw [act_iter]
  apply FixedRange.pt
  refine ⟨(FqSubfield p 1 r).subtype.injective, fun y => ?_⟩
  change y ^ (p ^ r) = y ↔ ∃ x : FqSubfield p 1 r, x.val = y
  have hmem : ∀ z : Bar p, z ∈ FqSubfield p 1 r ↔ z ^ (p ^ r) = z :=
    fun z => by rw [mem_fqSubfield_of_pos (by decide) hr, one_mul]
  rw [← hmem]
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩, fun ⟨x,h⟩ => h ▸ x.property⟩

private def coeff (d : ZMod p) : Bar p := algebraMap (ZMod p) (Bar p) d

private theorem coeff_iter (d : ZMod p) (j : ℕ) :
    iterateFrobenius (Bar p) p j (coeff d) = coeff d := by
  change (algebraMap (ZMod p) (Bar p) d) ^ (p ^ j) = algebraMap (ZMod p) (Bar p) d
  rw [← map_pow]
  congr 1
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private theorem frob_phase (e f : ℕ) (a b c : ZMod p) (j : ℕ) (x : Pt (Bar p) k) :
    total e f (coeff a) (coeff b) (coeff c) ((act p k)^[j] x) =
      total e f (coeff a) (coeff b) (coeff c) x ^ (p ^ j) := by
  rw [act_iter]
  have h := total_map (iterateFrobenius (Bar p) p j) e f (coeff a) (coeff b) (coeff c) x
  rwa [coeff_iter, coeff_iter, coeff_iter] at h

private theorem trace_eq (hr : 1 ≤ r) (e f : ℕ) (a b c : ZMod p) (x : Pt (FqSubfield p 1 r) k) :
    (∑ i ∈ Finset.range r, total e f (coeff a) (coeff b) (coeff c) ((act p k)^[i] (incl p k r x))) =
    algebraMap (ZMod p) (Bar p) (fqTrace p 1 r
      (total e f (zmodInFq p 1 r a) (zmodInFq p 1 r b) (zmodInFq p 1 r c) x)) := by
  have h := total_map (FqSubfield p 1 r).subtype e f
    (zmodInFq p 1 r a) (zmodInFq p 1 r b) (zmodInFq p 1 r c) x
  have he (d : ZMod p) : (FqSubfield p 1 r).subtype (zmodInFq p 1 r d) = coeff d := rfl
  rw [he, he, he] at h
  rw [algebraMap_fqTrace, max_eq_right hr, max_self, one_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [frob_phase, incl, h]; rfl

private theorem weight_eq (hr : 1 ≤ r) (e f : ℕ) (a b c : ZMod p) (x : Pt (FqSubfield p 1 r) k) :
    Birch.Orbit.weight p (act p k) (total e f (coeff a) (coeff b) (coeff c)) r (incl p k r x) =
      Birch.traceValue (fqTrace p 1 r
        (total e f (zmodInFq p 1 r a) (zmodInFq p 1 r b) (zmodInFq p 1 r c) x)) := by
  have hfix := ((incl_fixed (p := p) (k := k) hr).fix (incl p k r x)).mpr ⟨x, rfl⟩
  simp only [Birch.Orbit.weight, ite_eq_left hfix, trace_eq hr, Birch.Orbit.contribution,
    Birch.traceValue, map_eq_zero]

end Frobenius

theorem exists_euler_approx_moment (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p)
    (k N : ℕ) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ m ∈ Finset.Icc 1 N,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff m (PowerSeries.mk
            (fun j => if j = 0 then 0 else MM p e f a b c k j) * G) := by
  let A := (Finset.Icc 1 N).biUnion (fun r => Finset.univ.image (incl p k r))
  have hA (x : Pt (Bar p) k) :
      x ∈ A ↔ ∃ r ∈ Finset.Icc 1 N, (act p k)^[r] x = x := by
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun r =>
      and_congr_right fun h => ((incl_fixed (Finset.mem_Icc.mp h).1).fix x).symm
  have hp : ∀ x ∈ A, x ∈ periodicPts (act p k) := by
    intro x hx
    obtain ⟨r, hr, h⟩ := (hA x).mp hx
    exact mk_mem_periodicPts (Finset.mem_Icc.mp hr).1 h
  have hi : ∀ x ∈ A, ∀ n, (act p k)^[n] x ∈ A := by
    intro x hx n
    obtain ⟨r, hr, h⟩ := (hA x).mp hx
    exact (hA _).mpr ⟨r, hr, (IsPeriodicPt.apply_iterate h n).eq⟩
  let g : Pt (Bar p) k → Bar p := total e f (coeff a) (coeff b) (coeff c)
  have hweight (r : ℕ) (hr : r ∈ Finset.Icc 1 N) :
      (∑ x ∈ A, Birch.Orbit.weight p (act p k) g r x) = MM p e f a b c k r := by
    have hpos := (Finset.mem_Icc.mp hr).1
    have hfix := incl_fixed (p := p) (k := k) hpos
    have heq : (A.filter fun x => (act p k)^[r] x = x) =
        Finset.univ.image (incl p k r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← hfix.fix]
      exact ⟨And.right, fun h => ⟨(hA x).mpr ⟨r,hr,h⟩,h⟩⟩
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => (act p k)^[r] x = x) A) ?_,
      heq, Finset.sum_image hfix.inj.injOn, MM, ite_eq_right (by omega : r ≠ 0)]
    · exact Finset.sum_congr rfl fun x _ => weight_eq hpos e f a b c x
    · intro x hx h
      have hn : (act p k)^[r] x ≠ x := fun he => h (Finset.mem_filter.mpr ⟨hx,he⟩)
      exact ite_eq_right hn
  obtain ⟨G,hG,hder⟩ := Birch.Orbit.euler p (act p k) g A hp hi
  refine ⟨G,hG,fun m hm => ?_⟩
  rw [hder, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hzero : q.1 = 0
  · simp [hzero]
  have hle := (Finset.mem_Icc.mp hm).2
  have hd := Finset.mem_antidiagonal.mp hq
  rw [hweight q.1 (Finset.mem_Icc.mpr (by omega))]

end Dwork.FKM.LaurentMoment
