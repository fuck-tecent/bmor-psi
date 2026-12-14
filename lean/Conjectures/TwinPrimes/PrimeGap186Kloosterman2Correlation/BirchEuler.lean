import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchOrbit

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchEuler.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
A Frobenius action on affine points for the Birch moment. Its fixed points
over the algebraic closure are precisely the points of the required finite
extensions. Evaluation of the sum of the phases over the orbit is the
field trace. This identifies the integer counts with the logarithmic
derivative of a product of integral Euler factors through any finite order.
-/

noncomputable section
open scoped Classical
open Function

namespace Dwork.Birch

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

private theorem FixedRange.sum {i : A → B} {j : C → D} {σ : B → B} {τ : D → D}
    (hi : FixedRange i σ) (hj : FixedRange j τ) :
    FixedRange (Sum.map i j) (Sum.map σ τ) where
  inj := by
    rintro (_ | _) (_ | _) h <;> simp_all [hi.inj.eq_iff, hj.inj.eq_iff]
  fix := by
    rintro (x|y)
    · simp only [Sum.map_inl, Sum.inl.injEq, hi.fix]
      refine ⟨fun ⟨a,ha⟩ => ⟨.inl a, congr_arg Sum.inl ha⟩, ?_⟩
      rintro ⟨a|b,h⟩
      · exact ⟨a, Sum.inl.inj h⟩
      · contradiction
    · simp only [Sum.map_inr, Sum.inr.injEq, hj.fix]
      refine ⟨fun ⟨b,hb⟩ => ⟨.inr b, congr_arg Sum.inr hb⟩, ?_⟩
      rintro ⟨a|b,h⟩
      · contradiction
      · exact ⟨b, Sum.inr.inj h⟩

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

private def mapRaw (i : K →+* L) : Raw K → Raw L :=
  Prod.map (uMap i) (Prod.map (uMap i) (Prod.map (uMap i) (Prod.map (uMap i) (uMap i))))

private def mapAtom (i : K →+* L) : Atom K → Atom L :=
  Sum.map (mapRaw i) (Sum.map id (Sum.map i (Prod.map i i)))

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
  have hraw : FixedRange (mapRaw i) (mapRaw σ) :=
    hu.prod (hu.prod (hu.prod (hu.prod hu)))
  have hid : FixedRange (@id Unit) id := ⟨injective_id, fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩⟩
  have hatom : FixedRange (mapAtom i) (mapAtom σ) :=
    hraw.sum (hid.sum (hi.sum (hi.prod hi)))
  exact hu.prod (hatom.pi _)

private theorem total_map (i : K →+* L) (a b : Kˣ) (x : Pt K k) :
    total (uMap i a) (uMap i b) (mapPt i x) = i (total a b x) := by
  unfold total
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change phase (uMap i a * uMap i x.1 ^ 3) (uMap i b * uMap i x.1) (mapAtom i (x.2 j)) = _
  rw [← map_pow, ← map_mul, ← map_mul]
  cases x.2 j with
  | inl y =>
    obtain ⟨r,s,t,u,v⟩ := y
    simp only [mapAtom, Sum.map_inl, phase, mapRaw, Prod.map_apply, rawPhase,
      ← map_inv, ← map_mul, map_add]
    rfl
  | inr y => simp only [mapAtom, Sum.map_inr, phase, map_zero]

private theorem mapPt_id (x : Pt K k) : mapPt (RingHom.id K) x = x := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext i
    change mapAtom (RingHom.id K) (x.2 i) = x.2 i
    rcases x.2 i with y | y | y | y <;> rfl

private theorem mapPt_comp {M : Type*} [Field M] (j : L →+* M) (i : K →+* L)
    (x : Pt K k) : mapPt (j.comp i) x = mapPt j (mapPt i x) := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext t
    change mapAtom (j.comp i) (x.2 t) = mapAtom j (mapAtom i (x.2 t))
    rcases x.2 t with y | y | y | y <;> rfl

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

private def primeUnit (a : (ZMod p)ˣ) : (Bar p)ˣ :=
  uMap (algebraMap (ZMod p) (Bar p)) a

private theorem primeUnit_iter (a : (ZMod p)ˣ) (j : ℕ) :
    uMap (iterateFrobenius (Bar p) p j) (primeUnit a) = primeUnit a := by
  apply Units.ext
  change (algebraMap (ZMod p) (Bar p) a.val) ^ (p ^ j) =
    algebraMap (ZMod p) (Bar p) a.val
  rw [← map_pow]
  congr 1
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private theorem frob_phase (a b : (ZMod p)ˣ) (j : ℕ) (x : Pt (Bar p) k) :
    total (primeUnit a) (primeUnit b) ((act p k)^[j] x) =
      total (primeUnit a) (primeUnit b) x ^ (p ^ j) := by
  rw [act_iter]
  have h := total_map (iterateFrobenius (Bar p) p j) (primeUnit a) (primeUnit b) x
  rwa [primeUnit_iter, primeUnit_iter] at h

private theorem trace_eq (hr : 1 ≤ r) (a b : (ZMod p)ˣ) (x : Pt (FqSubfield p 1 r) k) :
    (∑ i ∈ Finset.range r, total (primeUnit a) (primeUnit b) ((act p k)^[i] (incl p k r x))) =
    algebraMap (ZMod p) (Bar p)
      (fqTrace p 1 r (total (zmodUnitInFq p 1 r a) (zmodUnitInFq p 1 r b) x)) := by
  have h := total_map (FqSubfield p 1 r).subtype (zmodUnitInFq p 1 r a) (zmodUnitInFq p 1 r b) x
  have hu (c : (ZMod p)ˣ) :
      uMap (FqSubfield p 1 r).subtype (zmodUnitInFq p 1 r c) = primeUnit c := by
    apply Units.ext
    rfl
  rw [hu, hu] at h
  rw [algebraMap_fqTrace, max_eq_right hr, max_self, one_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [frob_phase, incl, h]; rfl

private theorem weight_eq (hr : 1 ≤ r) (a b : (ZMod p)ˣ) (x : Pt (FqSubfield p 1 r) k) :
    Orbit.weight p (act p k) (total (primeUnit a) (primeUnit b)) r (incl p k r x) =
      traceValue (fqTrace p 1 r (total (zmodUnitInFq p 1 r a) (zmodUnitInFq p 1 r b) x)) := by
  have hfix := ((incl_fixed (p := p) (k := k) hr).fix (incl p k r x)).mpr ⟨x, rfl⟩
  simp only [Orbit.weight, ite_eq_left hfix, trace_eq hr, Orbit.contribution,
    traceValue, map_eq_zero]

end Frobenius

theorem exists_euler_approx_moment (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ)
    (k N : ℕ) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ m ∈ Finset.Icc 1 N,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff m (PowerSeries.mk
            (fun j => if j = 0 then 0 else MM p a b k j) * G) := by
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
  let g : Pt (Bar p) k → Bar p := total (primeUnit a) (primeUnit b)
  have hweight (r : ℕ) (hr : r ∈ Finset.Icc 1 N) :
      (∑ x ∈ A, Orbit.weight p (act p k) g r x) = MM p a b k r := by
    have hpos := (Finset.mem_Icc.mp hr).1
    have hfix := incl_fixed (p := p) (k := k) hpos
    have heq : (A.filter fun x => (act p k)^[r] x = x) =
        Finset.univ.image (incl p k r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← hfix.fix]
      exact ⟨And.right, fun h => ⟨(hA x).mpr ⟨r,hr,h⟩,h⟩⟩
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => (act p k)^[r] x = x) A) ?_,
      heq, Finset.sum_image hfix.inj.injOn, MM, ite_eq_right (by omega : r ≠ 0)]
    · exact Finset.sum_congr rfl fun x _ => weight_eq hpos a b x
    · intro x hx h
      have hn : (act p k)^[r] x ≠ x := fun he => h (Finset.mem_filter.mpr ⟨hx,he⟩)
      exact ite_eq_right hn
  obtain ⟨G,hG,hder⟩ := Orbit.euler p (act p k) g A hp hi
  refine ⟨G,hG,fun m hm => ?_⟩
  rw [hder, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hzero : q.1 = 0
  · simp [hzero]
  have hle := (Finset.mem_Icc.mp hm).2
  have hd := Finset.mem_antidiagonal.mp hq
  rw [hweight q.1 (Finset.mem_Icc.mpr (by omega))]

end Dwork.Birch
