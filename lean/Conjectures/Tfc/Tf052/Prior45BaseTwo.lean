import Conjectures.Tfc.Tf052.Prior45Radial
-- Adapted from Goldbach Proofs Tf011SmoothTests (Apache-2.0), two-moment argument.
noncomputable section
open MeasureTheory TfcTf000 Filter Set Topology Real
open MeasureTheory renaming volume → dv
namespace N11
lemma two {P:Parameters} {u v:R→R}
  (U:Slide015.Full P u v) (hw:Wt P.N P.alpha (wt P.p P.q u))
  (Q:2<P.q) {f:H P.N} (O:One f)
  (h:Moment P.p P.q u f (2-P.p)) (k:Moment P.p P.q u f (P.q-P.p)):f=0:=by
 have:NeZero P.N:=⟨Nat.ne_of_gt hw.dim⟩
 obtain ⟨S,hS,hord⟩:=O
 let m (x:X P.N):=u ‖x‖^(P.q-2)
 have pos (x:X P.N):=U.pos ‖x‖ (nN x)
 have mp (x):0< m x:=rP (pos x) _
 have mm {x y:X P.N} (xy:‖x‖<‖y‖):m y< m x:=
  Real.rpow_lt_rpow (pos y).le (U.anti (nN x) (nN y) xy) (sp Q)
 let s:=insert 0 (m '' {x | x∈S∧f.val x<0})
 let c:=sSup s
 have hi:BddAbove s:=by
  refine ⟨m 0,?_⟩
  rintro _ (rfl | ⟨x,_,rfl⟩)
  ·exact (mp _).le
  ·exact rle (pos x).le
    (U.profile_anti (nN _) (nN _) (by simp)) (snn0 Q.le)
 have M:∀ᵐ x∂dv,m x≠c:=by
  by_cases E:∃y,m y=c
  ·obtain ⟨y,Y⟩:=E
   have ha:∀ᵐ x∂dv,x∉Metric.sphere (0:X P.N) ‖y‖:=
    ae_iff.mpr (by simpa only[not_not,ofPred_mem_eq]using Measure.addHaar_sphere dv (0:X P.N) ‖y‖)
   filter_upwards[ha]with x hx h
   rw[←Y]at h
   simp only[Metric.mem_sphere,dZ]at hx
   exact hx (le_antisymm
    (lngt fun h'=>(mm h').ne h) (lngt fun h'=>(mm h').ne h.symm))
  ·exact Eventually.of_forall fun x hx=>E ⟨x,hx⟩
 let A (x:X P.N):=u ‖x‖^(2-P.p)*√(wt P.p P.q u ‖x‖)
 have ap (x):0<A x:=mP (rP (pos x) _)
  (Real.sqrt_pos.mpr (hw.pos _ (nN _)))
 have e:(fun x=> m x*(A x*f.val x))=
   fun x=>u ‖x‖^(P.q-P.p)*√(wt P.p P.q u ‖x‖)*f.val x:=by
  funext x
  simp only[m,A,←mA,←rA (pos x)]
  rw[show P.q-2+(2-P.p)=P.q-P.p by ring]
 have Z:=Conjectures.Tfc.SharedTwoMomentCrossing dv (fun x=>A x*f.val x) m c
  h.1 (by rw[e];exact k.1) (by
   filter_upwards[hS,M]with x hx E
   refine ⟨fun h'=> mD (ap x).le ?_,
    fun h'=> mN (ap x).le ?_,fun ha=>(E ha).elim⟩
   ·by_contra! hfx
    apply h'.not_ge
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro _ (rfl | ⟨y,⟨Y,hfy⟩,rfl⟩)
    ·exact (mp _).le
    ·exact rle (pos y).le (U.profile_anti (nN x) (nN y)
      (lngt fun hxy=>hord y Y x hx hxy hfy hfx)) (snn0 Q.le)
   ·by_contra! hfx
    exact h'.not_ge (le_csSup hi (Or.inr ⟨x,⟨hx,hfx⟩,rfl⟩))) h.2 (by rw[e];exact k.2)
 refine Subtype.ext (Lp.ext ?_)
 change f.val=ᵐ[dv] (0:Lp R 2 (dv:Measure (X P.N)))
 refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
 filter_upwards[Z]with x hx
 exact (mul_eq_zero.mp hx).resolve_left (ap x).ne'
end N11
