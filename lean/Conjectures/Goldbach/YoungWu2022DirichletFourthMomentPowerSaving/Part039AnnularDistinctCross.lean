import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

-- AnnularDistinctCross
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

theorem hurwitz_shared_ray_norm {p : ℕ} [Fact p.Prime] (G H : Finset (ℕ×ℕ)) (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    ‖hurwitzSignedPairDiscrepancy p (G×ˢH) s t W - hurwitzDistinctPhysicalDiscrepancy p (G×ˢH) s t W‖ ≤
    sqrt (∑ v∈G,‖W (v,s)‖^2)*sqrt (∑ v∈H,‖W (v,t)‖^2) := by
  classical
  let f (v : ℕ×ℕ) := if hurwitzSignedRayResidue p (v,s)=hurwitzSignedRayResidue p (v,t) then W (v,s)*conj (W (v,t)) else 0
  have d : hurwitzSignedPairDiscrepancy p (G×ˢH) s t W - hurwitzDistinctPhysicalDiscrepancy p (G×ˢH) s t W =
    ∑ v∈G∩H,f v := by
    rw [difference_flat,hurwitzDistinctPhysicalDiscrepancy,←sum_sub_distrib]
    trans ∑ z∈G×ˢH,if z.1=z.2 then f z.1 else 0
    · apply sum_congr rfl;intro z _
      by_cases same : z.1=z.2
      · rw [same];simp only [f,eq_self,ne_eq,not_true_eq_false,false_and,ite_false,ite_true]
        split_ifs <;> simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_zero] <;> ring
      · simp [same]
    · rw [sum_product,←sum_filter]
      simp [f,Finset.sum_filter]
  rw [d]
  apply (norm_sum_le ..).trans
  trans ∑ v∈G∩H,‖W (v,s)‖*‖W (v,t)‖
  · apply sum_le_sum;intro v _;dsimp only [f];split_ifs
    · simp
    · simpa only [norm_zero] using mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
    apply mul_le_mul (sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _=>sq_nonneg _)))
      (sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _=>sq_nonneg _))) (sqrt_nonneg _) (sqrt_nonneg _)

private theorem selected_diagonal (p : ℕ) [Fact p.Prime] {r D : ℝ} {S : Finset (ℕ×ℕ)}
    (_hs : HurwitzInAnnulus p r D S) (s : Bool) {A : ℝ}
    (k : ∀ a∈S,(∑ v∈hurwitzForwardRayCell p a,‖hurwitzMellinSignedRayWeight p (v,s)‖^2)≤A) :
    (∑ v∈hurwitzSelectedRays p S,‖hurwitzMellinSignedRayWeight p (v,s)‖^2)≤A*S.card := by
  let G:=hurwitzSelectedRays p S
  have hit (v : ℕ×ℕ) (h : v∈G) : hurwitzOrientedLevel v∈S := (mem_filter.mp h).2
  rw [←sum_fiberwise_of_maps_to hit]
  trans ∑ _a∈S,A
  · apply sum_le_sum;intro a ha
    have eq : (G.filter fun v=>hurwitzOrientedLevel v=a)=hurwitzForwardRayCell p a := by
      ext z;simp only [G,hurwitzSelectedRays,hurwitzForwardRayCell,mem_filter];grind
    rw [eq];exact k a ha
  · simp [mul_comm]

theorem hurwitz_annular_distinct_cross {r D : ℝ} (rp : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {S T : Finset (ℕ×ℕ)},
      HurwitzInAnnulus p r D S → HurwitzInAnnulus p r D T → ∀ s t : Bool,
      ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T) s t
        (hurwitzMellinSignedRayWeight p)‖ ≤ C*sqrt S.card*sqrt T.card := by
  obtain ⟨A,a0,E⟩:=hurwitz_annular_selected_energy (D:=D) rp
  obtain ⟨B,b0,K⟩:=hurwitz_annular_cell_diagonal (D:=D) rp
  refine ⟨A+B,add_nonneg a0 b0,?_⟩
  intro p _ S T hs ht s t
  let W:=hurwitzMellinSignedRayWeight p
  let G:=hurwitzSelectedRays p S
  let H:=hurwitzSelectedRays p T
  let F:=hurwitzSignedPairDiscrepancy p (G×ˢH) s t W
  let D0:=hurwitzDistinctPhysicalDiscrepancy p (G×ˢH) s t W
  have geom {a b c k l : ℝ} (c0 : 0≤c) (ap : a≤c*k) (bp : b≤c*l) :
      sqrt a*sqrt b≤c*sqrt k*sqrt l := by
    apply (mul_le_mul (sqrt_le_sqrt ap) (sqrt_le_sqrt bp) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
    rw [sqrt_mul c0,sqrt_mul c0]
    linear_combination sqrt k*sqrt l*(sq_sqrt c0)
  have e : ‖F‖≤A*sqrt S.card*sqrt T.card := (hurwitz_direction_geometric_mean p G H s t W).trans
    (geom a0 (E p _ S (fun _ ha=>hs.scope ha) s) (E p _ T (fun _ ha=>ht.scope ha) t))
  have b : ‖F-D0‖≤B*sqrt S.card*sqrt T.card := (hurwitz_shared_ray_norm G H s t W).trans
    (geom b0 (selected_diagonal p hs s (fun a ha=>K p a (hs.2 a ha).1 (hs.2 a ha).2 s))
      (selected_diagonal p ht t (fun a ha=>K p a (ht.2 a ha).1 (ht.2 a ha).2 t)))
  change ‖D0‖≤_
  rw [show D0=F-(F-D0) by abel]
  exact (norm_sub_le ..).trans ((add_le_add e b).trans_eq (by ring))

end YoungWu
end

-- FiniteDistinctEdge
section
open Real Finset
namespace YoungWu

theorem hurwitz_finite_distinct_edge {r D : ℝ} (rp : 0<r) {B : ℕ} (width : D≤r*(2:ℝ)^B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ},0≤δ → ∀ {S T : Finset (ℕ×ℕ)},
      HurwitzInAnnulus p r D S → HurwitzInAnnulus p r D T → (∀ a∈S,HurwitzPowerEdge p δ a) →
      ∀ s t : Bool,‖hurwitzDistinctPhysicalDiscrepancy p
        (hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T) s t (hurwitzSignedRayWeight p (p^2))‖≤
        C*sqrt (1+δ*log p)*sqrt (1+log p) := by
  obtain ⟨A,a0,F⟩:=hurwitz_annular_distinct_cross (D:=D) rp
  obtain ⟨U,u0,E⟩:=hurwitz_power_edge_card rp width
  obtain ⟨Z,z0,R⟩:=hurwitz_distinct_physical_weight_replacement (B:=0) le_rfl
  let V:=((B:ℝ)+1)*(1+2/log 2)
  have v0 : 0≤V:=by dsimp [V];positivity
  refine ⟨Z+A*sqrt U*sqrt V,by positivity,?_⟩
  intro p _ δ dp S T hs ht edge s t
  have hp:p.Prime:=Fact.out
  have lp:=log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp.one_le)
  let X:=sqrt (1+δ*log p)
  let Y:=sqrt (1+log (p:ℝ))
  have x1 : 1≤X:= (Real.one_le_sqrt.mpr (by linarith only [mul_nonneg dp lp]))
  have y1 : 1≤Y:= (Real.one_le_sqrt.mpr (by linarith only [lp]))
  have xy:=one_le_mul_of_one_le_of_one_le x1 y1
  let U0:=hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T
  have containment : U0⊆hurwitzRayPairs p (p^2) := product_subset_product ((filter_subset ..).trans (filter_subset ..)) ((filter_subset ..).trans (filter_subset ..))
  have w:=R p U0 containment s t
  simp only [neg_zero,rpow_zero,mul_one] at w
  let cur:=hurwitzDistinctPhysicalDiscrepancy p U0 s t (hurwitzSignedRayWeight p (p^2))
  let modl:=hurwitzDistinctPhysicalDiscrepancy p U0 s t (hurwitzMellinSignedRayWeight p)
  have n : ‖cur‖≤‖cur-modl‖+‖modl‖ := by simpa only [sub_add_cancel] using norm_add_le (cur-modl) modl
  have sc:=sqrt_le_sqrt (E p hp.pos δ dp S (fun a ha=>⟨(hs.scope ha).1,(hs.2 a ha).1,(hs.2 a ha).2,edge a ha⟩))
  have tc:=sqrt_le_sqrt (hurwitz_full_annulus_card rp width p ht)
  change sqrt T.card ≤ sqrt (V*(1+log (p:ℝ))) at tc
  rw [sqrt_mul u0] at sc
  rw [sqrt_mul v0] at tc
  have v:=mul_le_mul (mul_le_mul_of_nonneg_left sc a0) tc (sqrt_nonneg _) (by positivity)
  apply n.trans
  apply (add_le_add w ((F p hs ht s t).trans v)).trans
  change Z+A*(sqrt U*X)*(sqrt V*Y)≤(Z+A*sqrt U*sqrt V)*X*Y
  nlinarith only [le_mul_of_one_le_right z0 xy]

end YoungWu
end

-- HaarInverseAspect
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_haar_density_inv (f:ℝ→ℂ) (hi:IntegrableOn (fun R:ℝ=>R⁻¹ • f R) (Ioi 0)) :
    IntegrableOn (fun R:ℝ=>R⁻¹ • f R⁻¹) (Ioi 0) ∧
    (∫R in Ioi (0:ℝ),R⁻¹ • f R⁻¹)=(∫R in Ioi (0:ℝ),R⁻¹ • f R) :=by
  have equiv (g:ℝ→ℂ):MellinConvergent g 0 ↔ IntegrableOn (fun R:ℝ=>R⁻¹ • g R) (Ioi 0):=by
    simp only [MellinConvergent,zero_sub,Complex.cpow_neg_one,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul]
  have i:=(MellinConvergent.comp_rpow (f:=f) (s:=0) (a:= -1) (by norm_num)).2 (by simpa using (equiv f).2 hi)
  have val (g:ℝ→ℂ):mellin g 0=∫R in Ioi (0:ℝ),R⁻¹ • g R:=by
    simp only [mellin,zero_sub,Complex.cpow_neg_one,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul]
  refine ⟨(equiv _).1 (by simpa only [Real.rpow_neg_one] using i),?_⟩
  simpa only [neg_zero,val] using mellin_comp_inv f 0

end YoungWu
end

-- AngularGapJoin
section
open Complex Real MeasureTheory Set Filter Finset
open scoped Topology
namespace YoungWu

private theorem flip (f:ℝ→ℂ) :
    (∫u in (1:ℝ)..2,u⁻¹ • f (2/u))=(∫u in (1:ℝ)..2,u⁻¹ • f u) :=by
  let g:= (Set.Icc (1:ℝ) 2).indicator f
  have id (G:ℝ→ℂ) : mellin G 0=∫u in Set.Ioi (0:ℝ),u⁻¹ • G u:=by
    simp only [mellin,zero_sub,Complex.cpow_neg_one,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul]
  have conv : mellin (fun u:ℝ=>g (2/u)) 0=mellin g 0:=by
    change mellin (fun u:ℝ=>(fun a=>g (2*a)) u⁻¹) 0=_
    rw [mellin_comp_inv (fun a=>g (2*a)) 0,neg_zero,mellin_comp_mul_left g _ (by norm_num : (0:ℝ)<2),neg_zero,Complex.cpow_zero,one_smul]
  have loc (G:ℝ→ℂ) : (∫u in Set.Ioi (0:ℝ),(Set.Icc (1:ℝ) 2).indicator (fun u=>u⁻¹ • G u) u)=(∫u in (1:ℝ)..2,u⁻¹ • G u):=by
    rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr (show Set.Icc (1:ℝ) 2⊆Set.Ioi 0 from fun _ hu=>zero_lt_one.trans_le hu.1),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num)]
  have eqn {u:ℝ} (up:0<u) : 2/u∈Set.Icc (1:ℝ) 2 ↔ u∈Set.Icc (1:ℝ) 2:=by
    simp only [Set.mem_Icc,le_div_iff₀ up,div_le_iff₀ up,one_mul];constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [id,id] at conv
  rw [←loc (fun u=>f (2/u)),←loc f]
  calc
    _=(∫u in Set.Ioi (0:ℝ),u⁻¹ • g (2/u)):=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro u (up:0<u);by_cases h:u∈Set.Icc (1:ℝ) 2 <;> simp [g,h,eqn up]
    _=_:=conv.trans (setIntegral_congr_fun measurableSet_Ioi (fun u _=>by by_cases h:u∈Set.Icc (1:ℝ) 2 <;> simp [g,h]))

theorem hurwitz_haar_aspect_cell_inv (q:ℝ) (f:ℝ→ℂ) :
    hurwitzHaarAspectCell q (fun R=>f R⁻¹)=hurwitzHaarAspectCell q⁻¹ f :=by
  unfold hurwitzHaarAspectCell
  rw [←flip (fun u:ℝ=>∫v in (1:ℝ)..2,v⁻¹ • f (q*v/u)⁻¹)]
  apply intervalIntegral.integral_congr;intro u hu
  dsimp only
  apply congrArg (fun w:ℂ=>u⁻¹ • w)
  rw [←flip (fun v:ℝ=>f (q*v/(2/u))⁻¹)]
  apply intervalIntegral.integral_congr;intro v hv
  dsimp only
  rw [show (q*(2/v)/(2/u))⁻¹=q⁻¹*v/u by simp [div_eq_mul_inv,mul_inv_rev];ring]

theorem hurwitz_angular_gap_join_finite (D:ℕ) (f:ℝ→ℂ) :
    (∑i∈range (D+1),hurwitzHaarAspectCell ((2:ℝ)^i) f)+
    (∑i∈range D,hurwitzHaarAspectCell ((2:ℝ)^(i+1)) (fun R=>f R⁻¹))=
    ∑i∈range (2*D+1),hurwitzHaarAspectCell (hurwitzDyadicAspectScale D i) f :=by
  conv_rhs => rw [show 2*D+1=D+(D+1) by omega,Finset.sum_range_add]
  conv_lhs => rw [add_comm]
  apply congrArg₂ (fun x y:ℂ=>x+y)
  · conv_rhs => rw [←Finset.sum_range_reflect (fun i=>hurwitzHaarAspectCell (hurwitzDyadicAspectScale D i) f) D]
    apply Finset.sum_congr rfl;intro i hi
    rw [hurwitz_haar_aspect_cell_inv]
    apply congrArg (fun v=>hurwitzHaarAspectCell v f)
    have ih:=Finset.mem_range.mp hi
    dsimp only [hurwitzDyadicAspectScale]
    have pow:(2:ℝ)^D=(2:ℝ)^(D-1-i)*(2:ℝ)^(i+1):=by rw [←pow_add];congr 1;omega
    rw [pow];field_simp
  · apply Finset.sum_congr rfl;intro i _
    apply congrArg (fun v=>hurwitzHaarAspectCell v f)
    dsimp only [hurwitzDyadicAspectScale];rw [pow_add];field_simp

theorem hurwitz_angular_gap_join (f:ℝ→ℂ) (hi:IntegrableOn (fun R:ℝ=>R⁻¹ • f R) (Set.Ioi 0)) :
    Tendsto (fun D:ℕ=>(∑i∈range (D+1),hurwitzHaarAspectCell ((2:ℝ)^i) f)+
      (∑i∈range D,hurwitzHaarAspectCell ((2:ℝ)^(i+1)) (fun R=>f R⁻¹))) atTop
      (𝓝 (Real.log 2 • ∫R in Set.Ioi (0:ℝ),R⁻¹ • f R)) :=by
  simp_rw [hurwitz_angular_gap_join_finite];exact hurwitz_haar_aspect_sum_limit f hi

end YoungWu
end

-- UnequalFiniteWindow
section
open Finset Real
namespace YoungWu

theorem hurwitz_unequal_finite_of_raw {ε:ℝ} (ep:0<ε) (raw:HurwitzUnequalRectangleBound (ε/2)) :
    ∃ C:ℝ,0≤C ∧ ∀ (p H K V L:ℕ) [Fact p.Prime],0<H → 0<K → 0<V → 0<L →
    2*H<p → 2*K<p → 2*V<p → 2*L<p → ∀ {W T:ℝ},0≤W → 0≤T →
    (sqrt ((2*K:ℕ):ℝ)*sqrt ((2*H:ℕ):ℝ))*(sqrt ((2*L:ℕ):ℝ)*sqrt ((2*V:ℕ):ℝ))≤W*p →
    (p:ℝ)^2≤T*((H:ℝ)*K*V*L) → ∀ s t:Bool,
    ‖hurwitzFiniteOppositeBox p H K V L s t‖≤C*(1+W+(16*T)^(3/2:ℝ)*K*((L:ℝ)+V))*((p:ℝ)^ε/p) := by
  obtain ⟨A,a0,F⟩:=hurwitz_unequal_radial raw
  obtain ⟨B,b0,G⟩:=hurwitz_fkm_change_density ep
  obtain ⟨E,e0,N⟩:=hurwitz_finite_opposite_difference (B:=1) (by norm_num)
  let R:ℝ:=(1+6/(ε/2))^6
  have r0:0≤R:=by dsimp [R];positivity
  refine ⟨E+B+4*A*R,by positivity,?_⟩
  intro p H K V L _ hp kp vp lp ph pk pv pl W T w0 t0 vol mass s t
  let Z:=hurwitzFiniteOppositeBox p H K V L s t
  let M:=hurwitzFkmSignedBox p H K V L s t
  let P:=hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (s.xor t)) s t H (2*H) V (2*V) K (2*K) L (2*L)
  let X:=(H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))
  let S:=(16*T)^(3/2:ℝ)*K*((L:ℝ)+V)
  let q:=(p:ℝ)^ε/p
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have p1:(1:ℝ)≤p:=by exact_mod_cast pp
  have s0:0≤S:=by dsimp only [S];positivity
  have q0:0≤q:=by dsimp [q];positivity
  have expq: (p:ℝ)^(-1+ε)=q:=by dsimp only [q];rw [rpow_add pr,rpow_neg_one];ring
  have l1:1≤1+log (p:ℝ):=by linarith only [log_nonneg p1]
  have log2: (1+log (p:ℝ))^2≤R*(p:ℝ)^(ε/2):=(pow_le_pow_right₀ l1 (by decide : 2≤6)).trans (hurwitz_log_six (half_pos ep) p1)
  have x0:0≤X:=by dsimp [X];positivity
  have xbound:(p:ℝ)^3*X≤(16*T)^(3/2:ℝ):=by
    simpa only [one_pow,Nat.cast_one,one_rpow,one_mul,Nat.div_one,X,mul_assoc] using
      hurwitz_fkm_rescaled_mass (d:=1) (e:=1) pp (by decide) (by decide) hp kp vp lp t0 mass
  have we:=F p (hurwitzFkmPhase p (s.xor t)) H (2*H) V (2*V) K (2*K) L (2*L) hp (by omega) (by omega) ph vp (by omega) (by omega) pv
    kp (by omega) (by omega) pk lp (by omega) (by omega) pl s t
  have arr:‖P‖≤4*A*R*S*q:=by
    apply we.trans
    push_cast
    change A*(p:ℝ)^2*((p:ℝ)^(ε/2)*(2*K)*(2*L+2*V)*(1+log (p:ℝ))^2)*X≤_
    let k:ℝ:=K
    have z : (p:ℝ)^(ε/2)*(1+log (p:ℝ))^2≤R*(p:ℝ)^ε:=by
      apply (mul_le_mul_of_nonneg_left log2 (rpow_nonneg pr.le _)).trans_eq
      rw [mul_left_comm,←rpow_add pr,add_halves]
    have a : (p:ℝ)^2*X≤(16*T)^(3/2:ℝ)/p:=(le_div_iff₀ pr).mpr (by convert xbound using 1;ring)
    calc
      _ = (4*A*K*((L:ℝ)+V))*(((p:ℝ)^2*X)*((p:ℝ)^(ε/2)*(1+log (p:ℝ))^2)) := by ring
      _ ≤ (4*A*K*((L:ℝ)+V))*(((16*T)^(3/2:ℝ)/p)*(R*(p:ℝ)^ε)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul a z (by positivity) (by positivity)) (by positivity)
      _ = _ := by dsimp only [S,q];ring
  have mg : ‖M-P‖≤B*W*q:=by
    have z:=G p H (2*H) V (2*V) K (2*K) L (2*L) ph pl w0 vol s t
    rw [expq] at z;exact z
  have zm : ‖Z-M‖≤E*q:=by
    have z:=N p H K V L ph pk pv pl s t
    rw [rpow_neg_one,←one_div] at z
    exact z.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (one_le_rpow p1 ep.le) pr.le) e0)
  have tri:‖Z‖≤‖Z-M‖+‖M-P‖+‖P‖:=by
    have v:=norm_sub_le_norm_sub_add_norm_sub Z M P
    have h:=norm_sub_le_norm_sub_add_norm_sub Z P 0
    simpa only [sub_zero] using h.trans (add_le_add v le_rfl)
  apply tri.trans ((add_le_add (add_le_add zm mg) arr).trans ?_)
  change E*q+B*W*q+4*A*R*S*q≤(E+B+4*A*R)*(1+W+S)*q
  apply (show E*q+B*W*q+4*A*R*S*q=(E+B*W+4*A*R*S)*q by ring).le.trans
  apply mul_le_mul_of_nonneg_right _ q0
  nlinarith only [mul_nonneg e0 w0,mul_nonneg e0 s0,mul_nonneg b0 s0,b0,
    mul_nonneg a0 r0,mul_nonneg (mul_nonneg a0 r0) w0]
end YoungWu
end

-- UnequalCanonical
section
open Finset Real
namespace YoungWu

theorem hurwitz_unequal_radial_uniform {ε:ℝ} (ep:0<ε) :
    ∃ A:ℝ,0≤A ∧ ∀ {B:ℝ},1≤B → ∀ (p H K V L:ℕ) [Fact p.Prime],
    0<H → 0<K → 0<V → 0<L → 2*H<p → 2*K<p → 2*V<p → 2*L<p →
    (p:ℝ)≤B*((H:ℝ)*K) → (p:ℝ)≤B*((V:ℝ)*L) →
    (H:ℝ)*K≤B*p → (V:ℝ)*L≤B*p → L≤V → ∀ s t:Bool,
    ‖hurwitzFiniteOppositeBox p H K V L s t‖≤A*(1+4*B+2*(16*B^2)^(3/2:ℝ)*B)*((p:ℝ)^ε*((K:ℝ)/L)) := by
  obtain ⟨A,a0,F⟩:=hurwitz_unequal_finite_of_raw ep (hurwitz_unequal_rectangle (half_pos ep))
  refine ⟨A,a0,?_⟩
  intro B b1
  let Q:ℝ:=(16*B^2)^(3/2:ℝ)
  have q0:0≤Q:=by dsimp [Q];positivity
  intro p H K V L _ hp kp vp lp ph pk pv pl hlo vlo hup vup lv s t
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have klow:(1:ℝ)≤K:=by exact_mod_cast kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have bk:0≤B:=zero_le_one.trans b1
  have bound (x y:ℕ) (h:(y:ℝ)*x≤B*p):
      sqrt ((2*x:ℕ):ℝ)*sqrt ((2*y:ℕ):ℝ)≤2*sqrt (B*p):=by
    push_cast
    rw [←sqrt_mul (by positivity),←sqrt_sq (show 0≤(2:ℝ) by norm_num),←sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    norm_num
    nlinarith only [h]
  have vol: (sqrt ((2*K:ℕ):ℝ)*sqrt ((2*H:ℕ):ℝ))*(sqrt ((2*L:ℕ):ℝ)*sqrt ((2*V:ℕ):ℝ))≤(4*B)*p:=by
    apply (mul_le_mul (bound K H hup) (bound L V vup) (by positivity) (by positivity)).trans
    nlinarith only [sq_sqrt (mul_nonneg bk pp.le)]
  have mass:(p:ℝ)^2≤B^2*((H:ℝ)*K*V*L):=by
    have z:=mul_le_mul hlo vlo pp.le (by positivity)
    nlinarith only [z]
  have price:=F p H K V L hp kp vp lp ph pk pv pl (W:=4*B) (T:=B^2) (by positivity) (by positivity) vol mass s t
  let R:ℝ:=(K:ℝ)*p/L
  have r1:1≤R:=by
    apply (le_div_iff₀ lr).mpr
    have ll:(L:ℝ)≤p:=by exact_mod_cast (show L≤p by omega)
    nlinarith only [ll,mul_le_mul_of_nonneg_right klow pp.le]
  have kv:(K:ℝ)*((L:ℝ)+V)≤2*B*R:=by
    have le':(L:ℝ)≤V:=by exact_mod_cast lv
    have lv':(K:ℝ)*((L:ℝ)+V)≤2*K*V:=by nlinarith only [mul_le_mul_of_nonneg_left le' (Nat.cast_nonneg (α:=ℝ) K)]
    apply lv'.trans
    dsimp only [R]
    rw [←mul_div_assoc,le_div_iff₀ lr]
    nlinarith only [mul_le_mul_of_nonneg_left vup (Nat.cast_nonneg (α:=ℝ) K)]
  have rate:1+4*B+Q*K*((L:ℝ)+V)≤(1+4*B+2*Q*B)*R:=by
    nlinarith only [mul_le_mul_of_nonneg_left kv q0,mul_le_mul_of_nonneg_left r1 (show 0≤1+4*B by positivity)]
  apply price.trans
  change A*(1+4*B+Q*K*((L:ℝ)+V))*((p:ℝ)^ε/p)≤_
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rate a0) (by positivity : 0≤(p:ℝ)^ε/p)).trans_eq
  dsimp only [R,Q]
  field_simp

end YoungWu
end

-- UnequalSymmetry
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

private noncomputable def box (H K V L:ℕ) := hurwitzOppositeBoxSet H V (Ioc K (2*K)×ˢIoc L (2*L)) (fun _=>2*H) (fun _=>2*V)

private theorem mem_box {H K V L h k u v:ℕ} :
    ((h,k),(u,v))∈box H K V L ↔
      k∈Ioc K (2*K) ∧ u∈Ioc L (2*L) ∧ h∈Ioc H (2*H) ∧ h.Coprime k ∧
      v∈Ioc V (2*V) ∧ v.Coprime u:=by
  constructor
  · intro hz
    obtain ⟨⟨⟨k',u'⟩,h',v'⟩,hg,eq⟩:=mem_image.mp hz
    change ((h',k'),(u',v'))=((h,k),(u,v)) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩:=eq
    obtain ⟨m,n⟩:=mem_sigma.mp hg
    obtain ⟨a,b⟩:=mem_product.mp m
    obtain ⟨i,j⟩:=mem_product.mp n
    exact ⟨a,b,(mem_filter.mp i).1,(mem_filter.mp i).2,(mem_filter.mp j).1,(mem_filter.mp j).2⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact mem_image.mpr ⟨⟨(k,u),(h,v)⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨a,b⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨c,d⟩,mem_filter.mpr ⟨e,f⟩⟩⟩,rfl⟩

private def rev (z:(ℕ×ℕ)×(ℕ×ℕ)) := (z.2.swap,z.1.swap)

private theorem rev_box (H K V L:ℕ) : box V L H K=(box H K V L).image rev:=by
  ext ⟨⟨v,u⟩,k,h⟩
  constructor
  · intro w
    obtain ⟨a,b,c,d,e,f⟩:=mem_box.mp w
    exact mem_image.mpr ⟨((h,k),(u,v)),mem_box.mpr ⟨b,a,e,f,c,d⟩,rfl⟩
  · intro w
    obtain ⟨⟨⟨h',k'⟩,u',v'⟩,hg,he⟩:=mem_image.mp w
    change ((v',u'),(k',h'))=((v,u),(k,h)) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩:=he
    obtain ⟨a,b,c,d,e,f⟩:=mem_box.mp hg
    exact mem_box.mpr ⟨b,a,e,f,c,d⟩

theorem hurwitz_unequal_box_swap (p H K V L:ℕ) [Fact p.Prime]
    (ph:2*H<p) (pk:2*K<p) (pv:2*V<p) (pl:2*L<p) (s t:Bool) :
    hurwitzFiniteOppositeBox p V L H K t s=conj (hurwitzFiniteOppositeBox p H K V L s t):=by
  have sub:box H K V L⊆hurwitzRayPairs p (p^2):=by
    apply hurwitz_opposite_box_unit
    intro z hz
    obtain ⟨a,b⟩:=mem_product.mp hz
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp a).1,(mem_Ioc.mp a).2.trans_lt pk,
      Nat.zero_lt_of_lt (mem_Ioc.mp b).1,(mem_Ioc.mp b).2.trans_lt pl,ph,pv⟩
  unfold hurwitzFiniteOppositeBox hurwitzCenteredPairSum
  change (∑z∈box V L H K,_) = conj (∑z∈box H K V L,_)
  rw [rev_box H K V L,sum_image (show Function.Injective rev from fun a b h=>by
    have eq:=congrArg rev h;exact eq).injOn,map_sum]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hu,hv⟩:=mem_product.mp (sub hz)
  simp only [rev,hurwitz_signed_weight_swap hv,hurwitz_signed_weight_swap hu,
    hurwitz_signed_residue_swap,inv_inj,map_mul,map_sub,
    Complex.conj_conj,Complex.conj_ofReal]
  by_cases e:hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
  · simp only [e,ite_true,map_one];ring
  · simp only [e,Ne.symm e,ite_false,map_zero];ring

end YoungWu
end

-- ShortCoordinateCross
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

def HurwitzFullWindowChoice (p:ℕ) [Fact p.Prime] (T:ℝ) (G:Finset (ℕ×ℕ)) : Prop :=
  G=hurwitzForwardWindow p T ∨ G=(hurwitzForwardWindow p T).image Prod.swap ∨ G=hurwitzSymmetricWindow p T

end YoungWu
end

-- ShortCoordinateEndpoint
section
open Finset Real
open scoped Classical
namespace YoungWu
open private swap_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private theorem log_margin {p:ℕ} [Fact p.Prime] :
    (2:ℝ)≤(1+log (p:ℝ))^2 ∧ (4:ℝ)≤(1+log (p:ℝ))^4 := by
  have two := Real.log_two_gt_d9
  have lp:=log_le_log (by norm_num : 0<(2:ℝ)) (show (2:ℝ)≤p by exact_mod_cast (Fact.out:p.Prime).two_le)
  have l : (3/2:ℝ)≤1+log (p:ℝ) := by linarith
  constructor
  · exact (by norm_num : (2:ℝ)≤(3/2:ℝ)^2).trans (pow_le_pow_left₀ (by norm_num) l 2)
  · exact (by norm_num : (4:ℝ)≤(3/2:ℝ)^4).trans (pow_le_pow_left₀ (by norm_num) l 4)

theorem hurwitz_full_window_actual_area {p:ℕ} [Fact p.Prime] {F:ℝ} (_f0:0≤F) (G:Finset (ℕ×ℕ))
    (hg:HurwitzFullWindowChoice p ((1+log (p:ℝ))^F) G) {v:ℕ×ℕ} (hv:v∈G) :
    let L:=1+log (p:ℝ)
    v∈hurwitzUnitRays p (p^2) ∧ (p:ℝ)/L^(F+4)≤hurwitzRayArea v ∧ hurwitzRayArea v≤p*L^(F+4) := by
  intro L
  let T:=L^F
  let P (v:ℕ×ℕ):=v∈hurwitzUnitRays p (p^2) ∧ (p:ℝ)/L^(F+4)≤hurwitzRayArea v ∧ hurwitzRayArea v≤p*L^(F+4)
  have l1:1≤L:=by dsimp [L];linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have lp:=zero_lt_one.trans_le l1
  have tp:0<T:=rpow_pos_of_pos lp _
  have sz:4*T≤L^(F+4):=by
    rw [rpow_add lp,rpow_ofNat]
    exact (mul_le_mul_of_nonneg_right (log_margin (p:=p)).2 tp.le).trans_eq (mul_comm ..)
  have one {v:ℕ×ℕ} (h:v∈hurwitzForwardWindow p T):P v:=by
    obtain ⟨uv,orient,wlo,whi⟩:=mem_filter.mp h
    have kn:0<v.2:=(hurwitz_second_ray_facts (mem_filter.mp uv).1).2.1
    obtain ⟨lo,hi⟩:=hurwitz_oriented_area kn orient
    have ml:(hurwitzLevelArea (hurwitzOrientedLevel v):ℝ)≤hurwitzRayArea v := by unfold hurwitzRayArea;exact_mod_cast lo
    have mh:hurwitzRayArea v≤4*(hurwitzLevelArea (hurwitzOrientedLevel v):ℝ) := by unfold hurwitzRayArea;exact_mod_cast hi
    refine ⟨uv,(div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by positivity) sz).trans (wlo.trans ml),?_⟩
    exact mh.trans ((mul_le_mul_of_nonneg_left whi (by norm_num : 0≤(4:ℝ))).trans ((show 4*((p:ℝ)*T)=(p:ℝ)*(4*T) by ring).le.trans (mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg _))))
  have rev {v:ℕ×ℕ} (h:v∈(hurwitzForwardWindow p T).image Prod.swap):P v:=by
    obtain ⟨u,um,rfl⟩:=mem_image.mp h
    obtain ⟨ray,lo,hi⟩:=one um
    have ar:hurwitzRayArea u.swap=hurwitzRayArea u:=by simp [hurwitzRayArea,Nat.mul_comm]
    exact ⟨swap_unit ray,ar ▸ lo,ar ▸ hi⟩
  change P v
  rcases hg with rfl|rfl|rfl
  · exact one hv
  · exact rev hv
  · rcases mem_union.mp hv with h|h;exact one h;exact rev h

end YoungWu
end

-- ModularSeparation
section
open Finset Real
open scoped Classical
namespace YoungWu
open private detect from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
open private unit_interval from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

def hurwitzModularUnits (k x X:ℕ):Finset ℕ:=(Ioc x X).filter (fun h=>h.Coprime k)

noncomputable def hurwitzModularSign (p:ℕ) [Fact p.Prime] (s:Bool):(ZMod p)ˣ:=
  if s then -1 else 1

private theorem residue {p:ℕ} [Fact p.Prime] (s:Bool) (k l h j:ℕ):
    (h:ZMod p)*l=(hurwitzModularSign p s:ZMod p)*k*j ↔ (p:ℤ)∣hurwitzDeterminantForm k l s h j:=by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases s <;> simp [hurwitzDeterminantForm,hurwitzDetSign,hurwitzModularSign] <;>
    constructor <;> intro u <;> first | linear_combination u | linear_combination -u

theorem hurwitz_modular_separation {p k l x X y Y N:ℕ} [Fact p.Prime] (s:Bool)
    (sep:k*Y<l*(x+1)) (cap:X*l+Y*k≤p*N):
    (∑n∈hurwitzCompactLevels N,((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ))-
      ((hurwitzModularUnits k x X).card:ℝ)*(hurwitzModularUnits l y Y).card/p=
    (∑h∈hurwitzModularUnits k x X,∑j∈hurwitzModularUnits l y Y,
      hurwitzUnequalKernel (hurwitzModularSign p s) k h j l).re:=by
  let A:=hurwitzModularUnits k x X
  let B:=hurwitzModularUnits l y Y
  let F:=hurwitzDeterminantForm k l s
  have point (h:ℕ) (hh:h∈A) (j:ℕ) (hj:j∈B):
      (∑n∈hurwitzCompactLevels N,if F h j=(p:ℤ)*n then (1:ℝ) else 0)-(p:ℝ)⁻¹=
      (hurwitzUnequalKernel (hurwitzModularSign p s) k h j l).re:=by
    have a:=mem_Ioc.mp (mem_filter.mp hh).1
    have b:=mem_Ioc.mp (mem_filter.mp hj).1
    have big:k*j<l*h:=(Nat.mul_le_mul_left k b.2).trans_lt (sep.trans_le (Nat.mul_le_mul_left l a.1))
    have pos:(k:ℤ)*j<(l:ℤ)*h:=by exact_mod_cast big
    have nz:F h j≠0:=by
      cases s <;> simp only [F,hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true,mul_neg] <;>
        linarith only [pos,show 0≤(k:ℤ)*j by positivity]
    have sum:l*h+k*j≤p*N:=by simpa only [mul_comm l h,mul_comm k j] using
        (Nat.add_le_add (Nat.mul_le_mul_right l a.2) (Nat.mul_le_mul_right k b.2)).trans cap
    have sz:|F h j|≤(p:ℤ)*N:=by
      apply (abs_add_le ..).trans
      cases s <;> simpa [hurwitzDetSign,abs_mul] using (show (l:ℤ)*h+k*j≤(p:ℤ)*N by exact_mod_cast sum)
    rw [←detect (Fact.out:p.Prime).pos sz]
    simp only [and_iff_right nz,hurwitzUnequalKernel,residue,F]
    split_ifs <;> simp [←Complex.ofReal_natCast,←Complex.ofReal_inv]
  have eq:(∑n∈hurwitzCompactLevels N,((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ))=
      ∑h∈A,∑j∈B,∑n∈hurwitzCompactLevels N,if F h j=(p:ℤ)*n then (1:ℝ) else 0:=by
    simp_rw [sum_comm (s:=B) (t:=hurwitzCompactLevels N)]
    rw [sum_comm (s:=A)];apply sum_congr rfl;intro n _
    rw [←sum_product (f:=fun z:ℕ×ℕ=>if F z.1 z.2=(p:ℤ)*n then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have frac:((hurwitzModularUnits k x X).card:ℝ)*(hurwitzModularUnits l y Y).card/p=
      ∑_h∈A,∑_j∈B,(p:ℝ)⁻¹:=by simp only [A,B,sum_const,nsmul_eq_mul];ring
  rw [eq,frac]
  simp_rw [Complex.re_sum,←sum_sub_distrib]
  exact sum_congr rfl (fun h hh=>sum_congr rfl (point h hh))

theorem hurwitz_modular_independent {k l x X y Y:ℕ} (kp:0<k) (lp:0<l) (xx:x≤X) (yy:y≤Y):
    |((hurwitzModularUnits k x X).card:ℝ)*(hurwitzModularUnits l y Y).card-
      ((k.totient:ℝ)/k)*(l.totient/l)*(((X:ℝ)-x)*(Y-y))|≤
      2*(k.divisors.card:ℝ)*Y+2*(l.divisors.card:ℝ)*X:=by
  have single (u z Z:ℕ) (up:0<u) (zz:z≤Z):
      |((hurwitzModularUnits u z Z).card:ℝ)-((Z:ℝ)-z)*(u.totient/u)|≤2*(u.divisors.card:ℝ):=by
    have h:=unit_interval u z Z up zz
    rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,mul_one,nsmul_eq_mul,
       Nat.card_Ioc,Nat.cast_sub zz] at h
    exact h
  let A:ℝ:=(hurwitzModularUnits k x X).card
  let B:ℝ:=(hurwitzModularUnits l y Y).card
  let a:ℝ:=((X:ℝ)-x)*(k.totient/k)
  let b:ℝ:=((Y:ℝ)-y)*(l.totient/l)
  have by':|B|≤Y:=by
    dsimp only [B,hurwitzModularUnits];rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (card_filter_le ..).trans ((Nat.card_Ioc ..).le.trans (Nat.sub_le ..))
  have ax:|a|≤X:=by
    have kr:0<(k:ℝ):=Nat.cast_pos.mpr kp
    have tf:(k.totient:ℝ)/k≤1:=(div_le_iff₀ kr).mpr (by rw [one_mul];exact_mod_cast Nat.totient_le k)
    have z:0≤(X:ℝ)-x:=sub_nonneg.mpr (Nat.cast_le.mpr xx)
    dsimp only [a];rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right z tf).trans (sub_le_self _ (by positivity))
  have e: A*B-((k.totient:ℝ)/k)*(l.totient/l)*(((X:ℝ)-x)*(Y-y))=(A-a)*B+(B-b)*a:=by
    dsimp only [a,b];ring
  rw [e];apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (single k x X kp xx) by' (abs_nonneg _) (by positivity))
    (mul_le_mul (single l y Y lp yy) ax (abs_nonneg _) (by positivity))

end YoungWu
end

-- ModularAll
section
open Real Finset MeasureTheory
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_progression_area {p k l:ℝ} (pp:0<p) (kp:0<k) (lp:0<l) {r:ℕ} (rp:0<r)
    (s:Bool) {x X y Y:ℝ} (xx:x≤X) (yy:y≤Y) (S:Finset ℤ)
    (cover:∀j∈Set.Ioc y Y,∀n:ℤ,n≠0 → hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X → n∈S):
    |(∑n∈S.filter (fun n:ℤ=>r∣n.natAbs),hurwitzNormalizedChord k l (p*n) s x X y Y)-
      (X-x)*(Y-y)/(p*r)|≤3*(Y-y)/l:=by
  let I:=Set.Ioc y Y
  let V:=S.filter (fun n:ℤ=>r∣n.natAbs)
  let F (n:ℤ):ℝ→ℝ:=((hurwitzModularPartner k l (p*n) s)⁻¹'Set.Ioc x X).indicator (fun _=>1)
  let B:ℝ:=(X-x)*l/(p*r)
  have fin:volume I<⊤:=measure_Ioc_lt_top
  have int (n:ℤ) (_:n∈V):IntegrableOn (F n) I:=by
    exact (integrableOn_const (C:=(1:ℝ)) fin.ne).indicator
      ((hurwitz_modular_partner_continuous ..).measurable measurableSet_Ioc)
  have sumint:IntegrableOn (fun j=>∑n∈V,F n j) I:=integrable_finsetSum _ int
  have each (j:ℝ) (hj:j∈I):‖(∑n∈V,F n j)-B‖≤3:=by
    have cnt:=hurwitz_modular_ordinate_count pp lp rp k j s xx S (cover j hj)
    have eq:(∑n∈V,F n j)=
        ((S.filter (fun n:ℤ=>r∣n.natAbs ∧ hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X)).card:ℝ):=by
      simp only [F,Set.indicator,Set.mem_preimage]
      dsimp only [V];rw [←sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [Real.norm_eq_abs,eq];exact cnt
  have cost:=norm_setIntegral_le_of_norm_le_const fin each
  have vol:volume.real I=Y-y:=by rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr yy)]
  rw [Real.norm_eq_abs,integral_sub sumint (integrableOn_const (C:=B) fin.ne),
    integral_finsetSum V int,setIntegral_const,smul_eq_mul,vol] at cost
  have rep (n:ℤ):hurwitzNormalizedChord k l (p*n) s x X y Y=(∫j in I,F n j)/l:=
    hurwitz_modular_projection kp lp _ s xx yy
  have area:(X-x)*(Y-y)/(p*r)=(Y-y)*B/l:=by dsimp only [B];field_simp
  simp_rw [rep]
  rw [←sum_div,area,←sub_div,abs_div,abs_of_pos lp]
  exact div_le_div_of_nonneg_right cost lp.le

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_background {p:ℝ} (pp:0<p) {k l:ℕ} (kp:0<k) (lp:0<l)
    (s:Bool) {x X y Y:ℝ} (xx:x≤X) (yy:y≤Y) (S:Finset ℤ)
    (cover:∀j∈Set.Ioc y Y,∀n:ℤ,n≠0 → hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X → n∈S):
    |(∑n∈S,hurwitzDeterminantDensity n.natAbs k l*hurwitzNormalizedChord k l (p*n) s x X y Y)-
      ((k.totient:ℝ)/k)*(l.totient/l)*((X-x)*(Y-y)/p)|≤
    (k.divisors.card:ℝ)*l.divisors.card*((k.gcd l:ℝ)*(3*(Y-y)/l)):=by
  let F (n:ℤ):=hurwitzNormalizedChord k l (p*n) s x X y Y
  let B:ℝ:=(X-x)*(Y-y)/p
  let U:ℝ:=3*(Y-y)/l
  let μ (d:ℕ):ℝ:=(ArithmeticFunction.moebius d:ℝ)
  let g (d e:ℕ):=(k/d).gcd (l/e)
  let V (d e:ℕ):=S.filter (fun n:ℤ=>d*e*g d e∣n.natAbs)
  have kr:0<(k:ℝ):=Nat.cast_pos.mpr kp
  have lr:0<(l:ℝ):=Nat.cast_pos.mpr lp
  have u0:0≤U:=div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr yy)) lr.le
  have decomp:(∑n∈S,hurwitzDeterminantDensity n.natAbs k l*F n)=
      ∑d∈k.divisors,∑e∈l.divisors,μ d*μ e*(g d e:ℝ)*(∑n∈V d e,F n):=by
    unfold hurwitzDeterminantDensity
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro d _
    rw [sum_comm]
    apply sum_congr rfl;intro e _
    dsimp only [V];rw [mul_sum,sum_filter]
    apply sum_congr rfl;intro n _
    simp only [μ,g,ite_mul,zero_mul]
  have ind:((k.totient:ℝ)/k)*(l.totient/l)*B=∑d∈k.divisors,∑e∈l.divisors,μ d/d*(μ e/e)*B:=by
    rw [←hurwitz_totient_moebius_fraction kp,←hurwitz_totient_moebius_fraction lp]
    simp only [sum_mul,mul_sum,μ];rw [sum_comm]
  change |(∑n∈S,hurwitzDeterminantDensity n.natAbs k l*F n)-((k.totient:ℝ)/k)*(l.totient/l)*B|≤_
  rw [decomp,ind]
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  trans ∑_d∈k.divisors,∑_e∈l.divisors,(k.gcd l:ℝ)*U
  · apply sum_le_sum;intro d hd
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum;intro e he
    have dp:=Nat.pos_of_mem_divisors hd
    have ep:=Nat.pos_of_mem_divisors he
    have dk:=(Nat.mem_divisors.mp hd).1;have el:=(Nat.mem_divisors.mp he).1
    have gp:0<g d e:=Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp dk) dp)
    have gl:g d e≤k.gcd l:=Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ kp)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.div_dvd_of_dvd dk))
        ((Nat.gcd_dvd_right ..).trans (Nat.div_dvd_of_dvd el)))
    have h:=hurwitz_modular_progression_area pp kr lr (Nat.mul_pos (Nat.mul_pos dp ep) gp) s xx yy S cover
    let R:= (X-x)*(Y-y)/(p*(d*e*g d e:ℕ))
    have mu (a:ℕ):|μ a|≤1:=by dsimp only [μ];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
    have cap:|μ d*μ e*(g d e:ℝ)|≤k.gcd l:=by
      rw [abs_mul,abs_of_nonneg (show 0≤(g d e:ℝ) by positivity),abs_mul]
      simpa using mul_le_mul (mul_le_mul (mu d) (mu e) (abs_nonneg _) zero_le_one)
        (Nat.cast_le (α:=ℝ).mpr gl) (Nat.cast_nonneg _) (by norm_num)
    have id:μ d/d*(μ e/e)*B=μ d*μ e*(g d e:ℝ)*R:=by
      dsimp only [B,R];push_cast;field_simp
    change |μ d*μ e*(g d e:ℝ)*(∑n∈V d e,F n)-μ d/d*(μ e/e)*B|≤_
    rw [id,←mul_sub,abs_mul]
    exact mul_le_mul cap h (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]

end YoungWu

open Finset Real
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_cover {p k l x X y Y N:ℕ} (pp:0<p) (lp:0<l) (s:Bool)
    (cap:X*l+Y*k≤p*N) (j:ℝ) (hj:j∈Set.Ioc (y:ℝ) Y) (n:ℤ) (nz:n≠0)
    (inside:hurwitzModularPartner k l ((p:ℝ)*n) s j∈Set.Ioc (x:ℝ) X):n∈hurwitzCompactLevels N:=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have lr:0<(l:ℝ):=Nat.cast_pos.mpr lp
  have c:(X:ℝ)*l+(Y:ℝ)*k≤(p:ℝ)*N:=by exact_mod_cast cap
  have x0:0≤(x:ℝ)*l:=by positivity
  have j0:0≤(k:ℝ)*j:=mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hj.1.le)
  have j1:(k:ℝ)*j≤(k:ℝ)*Y:=mul_le_mul_of_nonneg_left hj.2 (Nat.cast_nonneg _)
  have X0:0≤(X:ℝ)*l:=by positivity
  simp only [hurwitzModularPartner,Set.mem_Ioc] at inside
  have low:=(lt_div_iff₀ lr).mp inside.1
  have high:=(div_le_iff₀ lr).mp inside.2
  have size:|(p:ℝ)*n|≤(p:ℝ)*N:=by
    rw [abs_le]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at low high <;>
      constructor <;> linarith only [c,x0,j0,j1,X0,low,high]
  rw [abs_mul,abs_of_pos pr] at size
  exact mem_erase.mpr ⟨nz,mem_Icc.mpr (abs_le.mp (by exact_mod_cast le_of_mul_le_mul_left size pr))⟩

set_option maxHeartbeats 900000 in
noncomputable def hurwitzModularCenterError (p k l N:ℕ) (s:Bool) (x X y Y:ℕ):ℝ:=
  ((hurwitzModularUnits k x X).card:ℝ)*(hurwitzModularUnits l y Y).card/p-
    ∑n∈hurwitzCompactLevels N,hurwitzDeterminantDensity n.natAbs k l*
      hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y/k

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_center {p k l x X y Y N:ℕ} (pp:0<p) (kp:0<k) (lp:0<l)
    (s:Bool) (xx:x≤X) (yy:y≤Y) (cap:X*l+Y*k≤p*N):
    |hurwitzModularCenterError p k l N s x X y Y|≤
      (2*(k.divisors.card:ℝ)*Y+2*(l.divisors.card:ℝ)*X)/p+
       (k.divisors.card:ℝ)*l.divisors.card*((k.gcd l:ℝ)*(3*(Y:ℝ)/l)):=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have h:=hurwitz_modular_background pr kp lp s (Nat.cast_le.mpr xx) (Nat.cast_le.mpr yy)
    (hurwitzCompactLevels N) (hurwitz_modular_cover pp lp s cap)
  let U:=((k.totient:ℝ)/k)*(l.totient/l)*(((X:ℝ)-x)*(Y-y))
  unfold hurwitzModularCenterError
  apply (abs_sub_le _ (U/p) _).trans
  apply add_le_add
  · rw [←sub_div,abs_div,abs_of_pos pr]
    exact div_le_div_of_nonneg_right (hurwitz_modular_independent kp lp xx yy) pr.le
  · rw [abs_sub_comm]
    have eq:U/p=((k.totient:ℝ)/k)*(l.totient/l)*(((X:ℝ)-x)*(Y-y)/p):=by dsimp only [U];ring
    rw [eq]
    have model (n:ℤ):hurwitzDeterminantDensity n.natAbs k l*hurwitzNormalizedChord k l ((p:ℝ)*n) s x X y Y=
        hurwitzDeterminantDensity n.natAbs k l*hurwitzDeterminantLength k l ((p:ℝ)*n) s x X y Y/k:=by
      rw [hurwitzNormalizedChord,mul_div_assoc]
    simp_rw [model] at h
    push_cast
    apply h.trans
    gcongr;exact sub_le_self _ (Nat.cast_nonneg _)

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_far_split {p k l x X y Y N:ℕ} [Fact p.Prime] (s:Bool)
    (sep:k*Y<l*(x+1)) (cap:X*l+Y*k≤p*N):
    (∑n∈hurwitzCompactLevels N,hurwitzModularPrimeError p k l n s x X y Y)=
    (∑h∈hurwitzModularUnits k x X,∑j∈hurwitzModularUnits l y Y,
      hurwitzUnequalKernel (hurwitzModularSign p s) k h j l).re+
    hurwitzModularCenterError p k l N s x X y Y:=by
  rw [←hurwitz_modular_separation s sep cap,hurwitzModularCenterError]
  simp only [hurwitzModularPrimeError,sum_sub_distrib];ring

end YoungWu

open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace YoungWu
open private transpose from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
open private kernel_scale from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox

set_option maxHeartbeats 900000 in
private theorem majorant {p:ℕ} [Fact p.Prime] (M X:ℕ) (H:ℕ→ℕ):
    ∃F:ZMod p→ℝ,(∀m,0≤F m) ∧
    (∀ (k:ℕ), k≤M → ∀m:ZMod p,‖intervalFourier p (H k+1:ℕ) (X-H k) m‖≤F m) ∧
    (∀ (b:Bool) (i n:ℕ),n∈hurwitzOppositePacket p b i →
      ‖(F (hurwitzOppositeSign b*(n:ZMod p)):ℂ)‖≤4*min (X:ℝ) ((p:ℝ)/(hurwitzOppositePacketCap p i:ℝ))) := by
  let f (m:ZMod p) (k:ℕ):=‖intervalFourier p (H k+1:ℕ) (X-H k) m‖
  have high (m:ZMod p):=exists_max_image (range (M+1)) (f m) (nonempty_range_iff.mpr (Nat.succ_ne_zero M))
  choose j hj best using high
  refine ⟨fun m=>f m (j m),fun _=>norm_nonneg _,fun k hk m=>best m k (mem_range.mpr (Nat.lt_succ_of_le hk)),?_⟩
  intro b i n hn
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  apply (hurwitz_opposite_interval_envelope _ _ hn).trans
  gcongr;exact Nat.sub_le ..

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_rays {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (K M V E X Y:ℕ) (H L:ℕ→ℕ), E<p → M<p →
    ‖∑k∈Ioc K M,∑h∈Ioc (H k) X,∑v∈Ioc V E,∑u∈Ioc (L v) Y,
      hurwitzUnequalKernel a k h u v‖≤C*(p:ℝ)^ε*M*((Y:ℝ)+E):=by
  obtain ⟨C,c0,cap⟩:=hurwitz_unequal_spectrum ee
  refine ⟨C,c0,?_⟩
  intro p _ a K M V E X Y H L ep mp
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  obtain ⟨F,f0,hf,fb⟩:=majorant (p:=p) M X H
  obtain ⟨G,g0,hg,gb⟩:=majorant (p:=p) E Y L
  let R (m n k v:ℕ):Prop:=(a:ZMod p)*(k:ZMod p)*(m:ZMod p)+(v:ZMod p)*(n:ZMod p)=0
  let z (m n k v:ℕ):=if R m n k v then
    intervalFourier p (H k+1:ℕ) (X-H k) m*intervalFourier p (L v+1:ℕ) (Y-L v) n else 0
  let w (m n k v:ℕ):ℝ:=if R m n k v then F m*G n else 0
  have nz {n low high:ℕ} (hn:n∈Ioc low high) (hi:high<p) : (n:ZMod p)≠0 := by
    intro e
    exact Nat.not_dvd_of_pos_of_lt (Nat.zero_le low|>.trans_lt (mem_Ioc.mp hn).1)
      ((mem_Ioc.mp hn).2.trans_lt hi) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have eq:(∑k∈Ioc K M,∑h∈Ioc (H k) X,∑v∈Ioc V E,∑u∈Ioc (L v) Y,
      hurwitzUnequalKernel a k h u v) =
      (p:ℂ)⁻¹*∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,z m n k v := by
    rw [←transpose (Ioc K M) (Ioc V E) (Ico 1 p) (Ico 1 p) (fun k v m n=>z m n k v),mul_sum]
    apply sum_congr rfl;intro k hk
    rw [sum_comm,mul_sum]
    apply sum_congr rfl;intro v hv
    exact hurwitz_unequal_fourier_row a (H k) X (L v) Y k v (nz hk mp) (nz hv ep)
  have b:=cap p a V E K M ep.le X Y (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun m=>F m) (fun n=>G n) fb gb
  have d:(∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,w m n k v)
      ≤C*(p:ℝ)^ε*p*M*((Y:ℝ)+E):=by
    apply le_trans _ b
    have e:(∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,
       if R m n k v then (F m:ℂ)*(G n:ℂ) else 0)=
        ((∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,w m n k v:ℝ):ℂ):=by
      simp only [w,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_mul,Complex.ofReal_zero]
    unfold R at e
    rw [e,Complex.norm_real,Real.norm_eq_abs];exact le_abs_self _
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (p:ℝ)⁻¹*(C*(p:ℝ)^ε*p*M*((Y:ℝ)+E)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pp.le)
      apply le_trans _ d
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro m _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro n _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro k hk
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro v hv
      dsimp only [w,z]
      split
      · rw [norm_mul]
        exact mul_le_mul (hf k (mem_Ioc.mp hk).2 _) (hg v (mem_Ioc.mp hv).2 _) (norm_nonneg _) (f0 _)
      · simp
    _ = _:=by field_simp

set_option maxHeartbeats 900000 in
private theorem pair_inv {R : Type*} [CommRing R] (K M : ℕ) (H:ℕ→ℕ) (B:ℕ) (f : ℕ→ℕ→R) :
    (∑ k∈Ioc K M,∑ h∈(Ioc (H k) B).filter (fun h=>h.Coprime k),f k h)=
    ∑ d∈Icc 1 M,(ArithmeticFunction.moebius d:R)*∑ m∈Ioc (K/d) (M/d),∑ x∈Ioc (H (d*m)/d) (B/d),f (d*m) (d*x) := by
  let F (k d : ℕ):=∑ x∈Ioc (H k/d) (B/d),f k (d*x)
  have row (k) (h : k∈Ioc K M) : (∑ h∈(Ioc (H k) B).filter (fun h=>h.Coprime k),f k h)=
      ∑ d∈Icc 1 M,if d∣k then (ArithmeticFunction.moebius d:R)*F k d else 0 := by
    have kp:0<k := (Nat.zero_le K).trans_lt (mem_Ioc.mp h).1
    rw [hurwitz_primitive_window_moebius kp,←sum_filter]
    have e : (Icc 1 M).filter (fun d=>d∣k)=k.divisors := by
      ext d;constructor
      · intro hd;exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,kp.ne'⟩
      · intro hd
        have dvd:=(Nat.mem_divisors.mp hd).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd kp dvd).trans (mem_Ioc.mp h).2⟩,dvd⟩
    rw [e]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl;intro d hd
  rw [←sum_filter,←mul_sum,hurwitz_divisor_window (mem_Icc.mp hd).1]

set_option maxHeartbeats 900000 in
private theorem double_inv {R : Type*} [CommRing R] (K M : ℕ) (H:ℕ→ℕ) (B L U:ℕ) (V:ℕ→ℕ) (E:ℕ) (f : ℕ→ℕ→ℕ→ℕ→R) :
    (∑ k∈Ioc K M,∑ h∈(Ioc (H k) B).filter (fun h=>h.Coprime k),
      ∑ u∈Ioc L U,∑ v∈(Ioc (V u) E).filter (fun v=>v.Coprime u),f k h u v)=
    ∑ d∈Icc 1 M,∑ e∈Icc 1 U,(ArithmeticFunction.moebius d:R)*(ArithmeticFunction.moebius e:R)*
      (∑ m∈Ioc (K/d) (M/d),∑ x∈Ioc (H (d*m)/d) (B/d),
        ∑ n∈Ioc (L/e) (U/e),∑ y∈Ioc (V (e*n)/e) (E/e),f (d*m) (d*x) (e*n) (e*y)) := by
  rw [pair_inv]
  apply sum_congr rfl;intro d _
  simp_rw [pair_inv L U V E]
  have swap (m:ℕ) (G:ℕ→ℕ→R):(∑x∈Ioc (H (d*m)/d) (B/d),∑e∈Icc 1 U,G x e)=(∑e∈Icc 1 U,∑x∈Ioc (H (d*m)/d) (B/d),G x e):=sum_comm
  simp_rw [swap]
  rw [sum_comm (s:=Ioc (K/d) (M/d)) (t:=Icc 1 U),mul_sum]
  apply sum_congr rfl;intro e _
  simp only [mul_assoc,mul_sum]

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_directed_fourier {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H:ℕ→ℕ) (B V E K M:ℕ) (L:ℕ→ℕ) (U:ℕ),E<p → M<p →
    ‖∑k∈Ioc K M,∑h∈(Ioc (H k) B).filter (fun h=>h.Coprime k),∑v∈Ioc V E,
      ∑u∈(Ioc (L v) U).filter (fun u=>u.Coprime v),hurwitzUnequalKernel a k h u v‖
      ≤C*(p:ℝ)^ε*M*((U:ℝ)+E)*(1+log p)^2:=by
  obtain ⟨C,c0,F⟩:=hurwitz_modular_rays ep
  refine ⟨C,c0,?_⟩;intro p _ a H B V E K M L U ve mp
  let c:=C*(p:ℝ)^ε
  let g:=c*M*((U:ℝ)+E)
  have cpos:0≤c:=by dsimp [c];positivity
  have gp:0≤g:=by dsimp [g];positivity
  rw [double_inv K M H B V E L U (fun k h v u=>hurwitzUnequalKernel a k h u v)]
  let μ (d:ℕ):ℂ:=ArithmeticFunction.moebius d
  have mo (d:ℕ):‖μ d‖≤1:=by rw [show μ d=((ArithmeticFunction.moebius d:ℤ):ℂ) from rfl,Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have bound (d:ℕ) (hd:d∈Icc 1 M) (e:ℕ) (he:e∈Icc 1 E) :
    ‖μ d*μ e*(∑k∈Ioc (K/d) (M/d),∑h∈Ioc (H (d*k)/d) (B/d),∑v∈Ioc (V/e) (E/e),∑u∈Ioc (L (e*v)/e) (U/e),
      hurwitzUnequalKernel a (d*k) (d*h) (e*u) (e*v))‖≤g*(d:ℝ)⁻¹*(e:ℝ)⁻¹:=by
    obtain ⟨d0,dm⟩:=mem_Icc.mp hd;obtain ⟨e0,eu⟩:=mem_Icc.mp he
    simp_rw [kernel_scale a d0 (dm.trans_lt mp) e0 (eu.trans_lt ve)]
    have q:=F p a (K/d) (M/d) (V/e) (E/e) (B/d) (U/e)
      (fun k=>H (d*k)/d) (fun v=>L (e*v)/e)
      ((Nat.div_le_self ..).trans_lt ve) ((Nat.div_le_self ..).trans_lt mp)
    rw [norm_mul,norm_mul]
    apply ((mul_le_mul_of_nonneg_right ((mul_le_mul (mo d) (mo e) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (norm_nonneg _)).trans_eq (one_mul _)).trans
    apply q.trans
    have frac (x j:ℕ) (_jp:0<j) : ((x/j:ℕ):ℝ)≤x*(j:ℝ)⁻¹:=by rw [←div_eq_mul_inv];exact Nat.cast_div_le
    calc
      _ ≤ c*((M:ℝ)*(d:ℝ)⁻¹)*(((U:ℝ)*(e:ℝ)⁻¹)+(E:ℝ)*(e:ℝ)⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (frac M d d0) cpos) (add_le_add (frac U e e0) (frac E e e0)) (by positivity) (by positivity)
      _ = _ := by dsimp only [g];ring
  have row (d:ℕ) (hd:d∈Icc 1 M) := (norm_sum_le ..).trans (sum_le_sum (bound d hd))
  have total:=(norm_sum_le ..).trans (sum_le_sum row)
  simp only [←mul_sum] at total
  have harmonic (X:ℕ) (xp:X<p) : (∑e∈Icc 1 X,(e:ℝ)⁻¹)≤1+log (p:ℝ):=by
    by_cases z:X=0
    · subst X;simp;exact le_trans (by norm_num : (0:ℝ)≤1) (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_le)))
    · exact (harmonic_sum_bound X).trans (add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) (Nat.cast_le.mpr xp.le)))
  have sumid:(∑ d∈Icc 1 M,g*(d:ℝ)⁻¹*(∑e∈Icc 1 E,(e:ℝ)⁻¹))=g*((∑ d∈Icc 1 M,(d:ℝ)⁻¹)*(∑e∈Icc 1 E,(e:ℝ)⁻¹)):=by rw [←sum_mul,←mul_sum,mul_assoc]
  apply total.trans
  rw [sumid]
  exact mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_mul (harmonic M mp) (harmonic E ve) (sum_nonneg (fun _ _=>by positivity)) (by positivity [log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_le : 1≤(p:ℝ))])) gp

end YoungWu

open Finset Real
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_log_budget {η:ℝ} (ep:0<η):
    ∃D:ℝ,0≤D ∧ ∀{p:ℕ},0<p →
    1+log (p:ℝ)≤D*(p:ℝ)^η ∧ ∀k:ℕ,0<k → k≤p → (k.divisors.card:ℝ)≤D*(p:ℝ)^η:=by
  obtain ⟨C,cp,h⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow ep
  refine ⟨C+1+1/η,by positivity,?_⟩
  intro p pp
  have u:1≤(p:ℝ)^η:=one_le_rpow (by exact_mod_cast pp) ep.le
  constructor
  · have l:=log_le_rpow_div (Nat.cast_nonneg p) ep
    simp only [div_eq_mul_inv] at l ⊢
    linarith only [l,u,show 0≤C*(p:ℝ)^η by positivity]
  · intro k kp kl
    apply (h k kp.ne').trans
    apply mul_le_mul _ (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr kl) ep.le) (by positivity) (by positivity)
    linarith [show 0≤1/η by positivity]

set_option maxHeartbeats 900000 in
private theorem aggregate {p a b A B X Y N:ℕ} (s:Bool) (x y:ℕ→ℕ)
    (pp:0<p) (bp:b<p) (Bp:B<p) (dy:B≤2*(A+1))
    (xx:∀k∈Ioc a b,x k≤X) (yy:∀l∈Ioc A B,y l≤Y) (cap:X*B+Y*b≤p*N)
    {W:ℝ} (lw:1+log (p:ℝ)≤W) (tau:∀k:ℕ,0<k → k≤p → (k.divisors.card:ℝ)≤W):
    |∑k∈Ioc a b,∑l∈Ioc A B,hurwitzModularCenterError p k l N s (x k) X (y l) Y|≤
      W^3*b*(2*(B:ℝ)*(X+Y)/p+6*Y):=by
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have w1:1≤W:=(le_add_of_nonneg_right (log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp))).trans lw
  have wp:0<W:=zero_lt_one.trans_le w1
  let S:=(Ioc a b)×ˢ(Ioc A B)
  have sub:S⊆Icc 1 b ×ˢ Icc 1 B:=by
    intro z hz
    obtain ⟨k,l⟩:=mem_product.mp hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp k).1,(mem_Ioc.mp k).2⟩,
      mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp l).1,(mem_Ioc.mp l).2⟩⟩
  let U:ℝ:=(A:ℝ)+1
  let V:ℝ:=2*((X:ℝ)+Y)/p+3*Y/U
  have up:0<U:=by dsimp only [U];positivity
  have v0:0≤V:=by dsimp only [V];positivity
  have gcd:(∑k∈Ioc a b,∑l∈Ioc A B,(k.gcd l:ℝ))≤(b:ℝ)*B*W:=by
    have g:=hurwitz_box_gcd_average b B S sub
    rw [show S=(Ioc a b)×ˢ(Ioc A B) from rfl,sum_product] at g
    apply g.trans
    apply mul_le_mul_of_nonneg_left (le_trans _ lw) (by positivity)
    apply add_le_add le_rfl
    by_cases z:min b B=0
    · rw [z,Nat.cast_zero,log_zero];exact log_nonneg (by exact_mod_cast pp)
    · exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) (Nat.cast_le.mpr ((min_le_left ..).trans bp.le))
  have col (k:ℕ) (hk:k∈Ioc a b) (l:ℕ) (hl:l∈Ioc A B):
      |hurwitzModularCenterError p k l N s (x k) X (y l) Y|≤(k.gcd l:ℝ)*(W^2*V):=by
    obtain ⟨ak,kb⟩:=mem_Ioc.mp hk;obtain ⟨al,lB⟩:=mem_Ioc.mp hl
    have kp:=Nat.zero_lt_of_lt ak;have lp:=Nat.zero_lt_of_lt al
    have z:X*l+Y*k≤p*N:=(Nat.add_le_add (Nat.mul_le_mul_left X lB) (Nat.mul_le_mul_left Y kb)).trans cap
    apply (hurwitz_modular_center pp kp lp s (xx k hk) (yy l hl) z).trans
    have tk:=tau k kp (kb.trans bp.le);have tl:=tau l lp (lB.trans Bp.le)
    have g1:1≤(k.gcd l:ℝ):=by exact_mod_cast Nat.gcd_pos_of_pos_left l kp
    have w2:W≤(k.gcd l:ℝ)*W^2:=(le_self_pow₀ w1 (by decide:2≠0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) g1)
    have ul:U≤(l:ℝ):=by dsimp only [U];exact_mod_cast al
    calc
      _ ≤ (2*((k.gcd l:ℝ)*W^2)*Y+2*((k.gcd l:ℝ)*W^2)*X)/p+W*W*((k.gcd l:ℝ)*(3*(Y:ℝ)/U)) := by
        apply add_le_add
        · have t1:=tk.trans w2;have t2:=tl.trans w2;gcongr
        · gcongr
      _ = _:=by dsimp only [V];ring
  apply (abs_sum_le_sum_abs ..).trans
  trans ∑k∈Ioc a b,∑l∈Ioc A B,(k.gcd l:ℝ)*(W^2*V)
  · exact sum_le_sum (fun k hk=>(abs_sum_le_sum_abs ..).trans (sum_le_sum (col k hk)))
  simp_rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right gcd (by positivity : 0≤W^2*V)).trans
  have bu:(B:ℝ)/U≤2:=(div_le_iff₀ up).mpr (by dsimp only [U];exact_mod_cast dy)
  calc
    _ = W^3*b*(2*(B:ℝ)*(X+Y)/p+(B:ℝ)/U*(3*Y)):=by dsimp only [V];ring
    _ ≤ W^3*b*(2*(B:ℝ)*(X+Y)/p+2*(3*Y)):=by gcongr
    _ = _:=by ring

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_far {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} [Fact p.Prime] (s:Bool) (a b A B X Y N:ℕ) (x y:ℕ→ℕ),
      b<p → B<p → B≤2*(A+1) → (∀k∈Ioc a b,x k≤X) → (∀l∈Ioc A B,y l≤Y) →
      (∀k∈Ioc a b,∀l∈Ioc A B,k*Y<l*(x k+1)) → X*B+Y*b≤p*N →
    |∑k∈Ioc a b,∑l∈Ioc A B,∑n∈hurwitzCompactLevels N,hurwitzModularPrimeError p k l n s (x k) X (y l) Y|≤
      C*(p:ℝ)^ε*b*((Y:ℝ)+B+B*(X+Y)/p):=by
  let η:=ε/3
  have e0:0<η:=by dsimp only [η];positivity
  obtain ⟨C,c0,h⟩:=hurwitz_modular_directed_fourier e0
  obtain ⟨D,d0,w⟩:=hurwitz_modular_log_budget e0
  refine ⟨C*D^2+6*D^3,by positivity,?_⟩
  intro p _ s a b A B X Y N x y bp Bp dy xx yy sep cap
  have pp:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  obtain ⟨lw,tau⟩:=w pp
  let r:=hurwitzModularSign p s
  let F (k l:ℕ):=∑h∈hurwitzModularUnits k (x k) X,∑j∈hurwitzModularUnits l (y l) Y,
      hurwitzUnequalKernel r k h j l
  let U:=∑k∈Ioc a b,∑l∈Ioc A B,F k l
  have eq:(∑k∈Ioc a b,∑l∈Ioc A B,∑n∈hurwitzCompactLevels N,
        hurwitzModularPrimeError p k l n s (x k) X (y l) Y)=
      U.re+∑k∈Ioc a b,∑l∈Ioc A B,hurwitzModularCenterError p k l N s (x k) X (y l) Y:=by
    simp only [U,Complex.re_sum,←sum_add_distrib]
    apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
    exact hurwitz_modular_far_split s (sep k hk l hl)
      ((Nat.add_le_add (Nat.mul_le_mul_left X (mem_Ioc.mp hl).2) (Nat.mul_le_mul_left Y (mem_Ioc.mp hk).2)).trans cap)
  have four:|U.re|≤C*(p:ℝ)^η*b*((Y:ℝ)+B)*(D*(p:ℝ)^η)^2:=by
    apply (Complex.abs_re_le_norm U).trans
    have sw (k:ℕ):(∑l∈Ioc A B,F k l)=∑h∈hurwitzModularUnits k (x k) X,∑l∈Ioc A B,
        ∑j∈hurwitzModularUnits l (y l) Y,hurwitzUnequalKernel r k h j l:=sum_comm
    dsimp only [U];simp_rw [sw]
    apply (h p r x X A B a b y Y Bp bp).trans
    have l0:0≤1+log (p:ℝ):=add_nonneg zero_le_one (log_nonneg (by exact_mod_cast pp))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 lw 2) (by positivity)
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add four (aggregate s x y pp bp Bp dy xx yy cap lw tau)).trans
  have pw:(p:ℝ)^ε=((p:ℝ)^η)^3:=by rw [←rpow_mul_natCast pr.le];dsimp only [η];congr 1;ring
  rw [pw]
  let Q:ℝ:=B*((X:ℝ)+Y)/p
  have q0:0≤Q:=by dsimp only [Q];positivity
  have u:0≤C*D^2*((p:ℝ)^η)^3*b*Q:=by positivity
  have v:0≤D^3*((p:ℝ)^η)^3*b*Q:=by positivity
  have w':0≤D^3*((p:ℝ)^η)^3*b*B:=by positivity
  dsimp only [Q] at u v
  simp only [div_eq_mul_inv] at u v ⊢
  linarith only [u,v,w']

end YoungWu

open Real Finset
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 900000 in
def hurwitzModularTranslate (s:Bool) (l j:ℕ):ℕ:=if s then j+l else j-l

set_option maxHeartbeats 900000 in
private theorem points_iff (k l:ℕ) (n:ℤ) (s:Bool) (x X y Y h j:ℕ):
    (h,j)∈hurwitzPrimitiveDeterminantPoints k l n s x X y Y ↔
    x<h ∧ h≤X ∧ h.Coprime k ∧ y<j ∧ j≤Y ∧ j.Coprime l ∧ hurwitzDeterminantForm k l s h j=n:=by
  simp only [hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,mem_Ioc,and_assoc]

set_option maxHeartbeats 900000 in
private theorem translate_points (k l:ℕ) (n:ℤ) (s:Bool) (U y Y:ℕ) (ly:l≤y):
    (hurwitzPrimitiveDeterminantPoints k l n s k (U+k) y Y).card=
    (hurwitzPrimitiveDeterminantPoints k l n s 0 U (hurwitzModularTranslate s l y)
      (hurwitzModularTranslate s l Y)).card:=by
  have sub {a b:ℕ} (h:b≤a): (a-b).Coprime b ↔ a.Coprime b:=by
    rw [←Nat.coprime_add_self_left,Nat.sub_add_cancel h]
  refine card_bij' (fun z _=>(z.1-k,hurwitzModularTranslate s l z.2))
      (fun z _=>(z.1+k,hurwitzModularTranslate (!s) l z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨h,j⟩ hz
    obtain ⟨kh,hu,hk,yj,jy,jl,eq⟩:=(points_iff ..).mp hz
    rw [points_iff]
    have lj:=ly.trans yj.le
    cases s <;> simp only [hurwitzModularTranslate,Bool.false_eq_true,ite_false,ite_true,
      sub kh.le,sub lj,Nat.coprime_add_self_left]
    all_goals
      refine ⟨by omega,by omega,hk,by omega,by omega,jl,?_⟩
      simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true,
        Nat.cast_sub kh.le,Nat.cast_sub lj,Nat.cast_add] at eq ⊢
      linear_combination eq
  · rintro ⟨h,j⟩ hz
    obtain ⟨kh,hu,hk,yj,jy,jl,eq⟩:=(points_iff ..).mp hz
    rw [points_iff]
    cases s <;> simp only [hurwitzModularTranslate,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true,Nat.coprime_add_self_left] at yj jy ⊢
    · refine ⟨by omega,by omega,hk,by omega,by omega,jl,?_⟩
      simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,Nat.cast_add] at eq ⊢
      linear_combination eq
    · have lj:l≤j:=by omega
      rw [sub lj]
      refine ⟨by omega,by omega,hk,by omega,by omega,jl,?_⟩
      simp only [hurwitzDeterminantForm,hurwitzDetSign,ite_true,Nat.cast_add,Nat.cast_sub lj] at eq ⊢
      linear_combination eq
  · rintro ⟨h,j⟩ hz
    obtain ⟨kh,_,_,yj,_⟩:=(points_iff ..).mp hz
    cases s <;> simp only [hurwitzModularTranslate,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true,Prod.mk.injEq] <;> omega
  · rintro ⟨h,j⟩ hz
    obtain ⟨_,_,_,yj,_⟩:=(points_iff ..).mp hz
    cases s <;> simp only [hurwitzModularTranslate,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true,Prod.mk.injEq] at yj ⊢ <;> omega

set_option maxHeartbeats 900000 in
private theorem point_upper {k l h j Y U:ℕ} {n:ℤ} {s:Bool} (lp:0<l)
    (big:n.natAbs+k*Y≤U) (jy:j≤Y) (eq:hurwitzDeterminantForm k l s h j=n): h≤U:=by
  have nn:n≤(n.natAbs:ℤ):=Int.le_natAbs
  have kj:(k:ℤ)*j≤(k:ℤ)*Y:=by exact_mod_cast Nat.mul_le_mul_left k jy
  have cap:(n.natAbs:ℤ)+(k:ℤ)*Y≤U:=by exact_mod_cast big
  have h0:(h:ℤ)≤(l:ℤ)*h:=by exact_mod_cast Nat.le_mul_of_pos_left h lp
  have bound:(h:ℤ)≤U:=by
    cases s <;> simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true] at eq
    all_goals linarith only [h0,eq,kj,nn,cap,show 0≤(k:ℤ)*j by positivity]
  exact_mod_cast bound

set_option maxHeartbeats 900000 in
private theorem split_points {k l X y Y U:ℕ} {n:ℤ} (s:Bool) (lp:0<l)
    (kx:k≤X) (xu:X≤U) (big:n.natAbs+k*Y≤U):
    (hurwitzPrimitiveDeterminantPoints k l n s k X y Y).card+
      (hurwitzPrimitiveDeterminantPoints k l n s X U y Y).card=
      (hurwitzPrimitiveDeterminantPoints k l n s k (U+k) y Y).card:=by
  let P:=fun (x z:ℕ)=>hurwitzPrimitiveDeterminantPoints k l n s x z y Y
  have dis: Disjoint (P k X) (P X U):=by
    apply disjoint_left.mpr
    rintro ⟨h,j⟩ a b
    exact (not_lt.mpr ((points_iff ..).mp a).2.1) ((points_iff ..).mp b).1
  have un:P k X ∪ P X U=P k (U+k):=by
    ext ⟨h,j⟩
    simp only [P,mem_union,points_iff]
    constructor
    · rintro (⟨a,b,z⟩|⟨a,b,z⟩)
      · exact ⟨a,by omega,z⟩
      · exact ⟨by omega,by omega,z⟩
    · rintro ⟨a,b,c,d,e,f,g⟩
      by_cases hx:h≤X
      · exact Or.inl ⟨a,hx,c,d,e,f,g⟩
      · exact Or.inr ⟨lt_of_not_ge hx,point_upper lp big e g,c,d,e,f,g⟩
  exact (card_union_of_disjoint dis).symm.trans (congrArg card un)

set_option maxHeartbeats 900000 in
private theorem chord_translate {k l:ℕ} (kp:0<k) (lp:0<l) (n:ℤ) (s:Bool)
    (U y Y:ℕ) (ly:l≤y) (yy:y≤Y):
    hurwitzNormalizedChord k l n s k (U+k:ℕ) y Y=
    hurwitzNormalizedChord k l n s 0 U (hurwitzModularTranslate s l y) (hurwitzModularTranslate s l Y):=by
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  have sy:hurwitzModularTranslate s l y≤hurwitzModularTranslate s l Y:=by
    cases s <;> simp [hurwitzModularTranslate] <;> omega
  rw [hurwitz_chord_four_ramps kr lr n s _ _ _ _ (by exact_mod_cast Nat.le_add_left k U) (by exact_mod_cast yy),
      hurwitz_chord_four_ramps kr lr n s _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast sy)]
  cases s <;> simp only [hurwitzModularTranslate,Bool.false_eq_true,ite_false,ite_true,
    Nat.cast_sub ly,Nat.cast_sub (ly.trans yy),Nat.cast_add]
  all_goals ring_nf

set_option maxHeartbeats 900000 in
private theorem split_chord {k l X y Y U:ℕ} {n:ℤ} (s:Bool) (kp:0<k) (lp:0<l)
    (kx:k≤X) (xu:X≤U) (yy:y≤Y) (big:n.natAbs+k*Y≤U):
    hurwitzNormalizedChord k l n s k X y Y+hurwitzNormalizedChord k l n s X U y Y=
    hurwitzNormalizedChord k l n s k (U+k:ℕ) y Y:=by
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  have nn:(n:ℝ)≤n.natAbs:=by
    have e : (n:ℝ) ≤ ((n.natAbs:ℤ):ℝ) := Int.cast_le.mpr Int.le_natAbs
    simpa using e
  have cap:(n.natAbs:ℝ)+(k:ℝ)*Y≤U:=by exact_mod_cast big
  have ul:(U:ℝ)≤(U:ℝ)*l:=by exact_mod_cast Nat.le_mul_of_pos_right U lp
  have ub:((n:ℝ)+(if s then -((k:ℝ)*y) else (k:ℝ)*Y))/l≤U:=by
    apply (div_le_iff₀ lr).mpr
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [nn,cap,ul,show 0≤(k:ℝ)*Y by positivity,show 0≤(k:ℝ)*y by positivity]
  have h:hurwitzNormalizedChord k l n s k (U+k:ℕ) y Y=hurwitzNormalizedChord k l n s k U y Y:=by
    have u:(U:ℝ)≤(U+k:ℕ):=by exact_mod_cast Nat.le_add_right U k
    simp only [hurwitzNormalizedChord,hurwitzDeterminantLength,hurwitzDeterminantUpper,
      min_eq_right (ub.trans u),min_eq_right ub]
  have yr:(y:ℝ)≤Y:=by exact_mod_cast yy
  rw [h,hurwitz_chord_four_ramps kr lr n s _ _ _ _ (by exact_mod_cast kx) yr,
    hurwitz_chord_four_ramps kr lr n s _ _ _ _ (by exact_mod_cast xu) yr,
    hurwitz_chord_four_ramps kr lr n s _ _ _ _ (by exact_mod_cast kx.trans xu) yr]
  ring

set_option maxHeartbeats 900000 in
theorem hurwitz_modular_shear {p k l X y Y U:ℕ} {n:ℤ} (s:Bool) (kp:0<k) (lp:0<l)
    (kx:k≤X) (xu:X≤U) (ly:l≤y) (yy:y≤Y) (big:((p:ℤ)*n).natAbs+k*Y≤U):
    hurwitzModularPrimeError p k l n s k X y Y =
    hurwitzModularPrimeError p k l n s 0 U (hurwitzModularTranslate s l y) (hurwitzModularTranslate s l Y)-
    hurwitzModularPrimeError p k l n s X U y Y:=by
  have c:=split_points (y:=y) s lp kx xu big
  rw [translate_points _ _ _ s U y Y ly] at c
  have d:=split_chord s kp lp kx xu yy big
  rw [chord_translate kp lp _ s U y Y ly yy] at d
  have cc:=congrArg (fun t:ℕ=>(t:ℝ)) c
  simp only [Nat.cast_add] at cc
  simp only [hurwitzNormalizedChord] at d
  unfold hurwitzModularPrimeError
  simp only [Nat.cast_zero,mul_div_assoc]
  rw [←cc,←d];ring

open private sum_cost from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation

set_option maxHeartbeats 1200000 in
theorem hurwitz_modular_directed_row {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀{p l:ℕ},p.Prime → 0<l → l<p → ∀{n:ℤ},0<n.natAbs →
    ∀(s:Bool) (a b x X y Y J:ℕ),a≤b → b<p → b≤X → x≤X → l≤y → y≤Y → 0<J → b*n.natAbs≤J*l →
    |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X y Y|≤
      3*((n.natAbs.divisors.card:ℝ)^3*hurwitzModularCost C ε l b (2*Y) n.natAbs J):=by
  obtain ⟨C,cp,main⟩:=hurwitz_modular_estimate ee
  refine ⟨C,cp,?_⟩
  intro p l hp lp ll n np s a b x X y Y J ab bp bx xx ly yy jp width
  let T:=(n.natAbs.divisors.card:ℝ)^3*hurwitzModularCost C ε l b (2*Y) n.natAbs J
  let P (k:ℕ):=hurwitzModularPrimeError p k l n s (max x k) X y Y
  let U:=X+(((p:ℤ)*n).natAbs+b*Y)
  let m:=min (max a x) b
  have am:a ≤ m :=le_min (le_max_left ..) ab
  have mb:m≤b:=min_le_right ..
  have xu:X≤U:=Nat.le_add_right ..
  have yl:Y≤2*Y:=by omega
  have aux (d e r R t V:ℕ) (de:d≤e) (eb:e≤b) (rR:r≤R) (tv:t≤V) (vl:V≤2*Y):
      |∑k∈Ioc d e,hurwitzModularPrimeError p k l n s r R t V|≤T:=by
    have w: e*n.natAbs≤J*l:=(Nat.mul_le_mul_right _ eb).trans width
    apply (main hp lp ll np s d e r R t V J de (eb.trans_lt bp) rR tv jp w).trans
    dsimp only [T,hurwitzModularCost]
    gcongr
  have low:|∑k∈Ioc a m,P k|≤T:=by
    apply le_trans _ (aux a m x X y Y am mb xx yy yl)
    apply le_of_eq;congr 1;apply sum_congr rfl;intro k hk
    obtain ⟨ak,km⟩:=mem_Ioc.mp hk
    have kx:k≤x:=by dsimp only [m] at km;omega
    dsimp only [P];rw [max_eq_left kx]
  let f:=hurwitzModularTranslate s l
  have fy:f y≤f Y:=by dsimp only [f,hurwitzModularTranslate];split <;> omega
  have fv:f Y≤2*Y:=by dsimp only [f,hurwitzModularTranslate];split <;> omega
  have point (k:ℕ) (hk:k∈Ioc m b):P k=
      hurwitzModularPrimeError p k l n s 0 U (f y) (f Y)-
      hurwitzModularPrimeError p k l n s X U y Y:=by
    obtain ⟨mk,kb⟩:=mem_Ioc.mp hk
    have xk:x≤k:=by dsimp only [m] at mk;omega
    dsimp only [P];rw [max_eq_right xk]
    exact hurwitz_modular_shear s (Nat.zero_lt_of_lt mk) lp (kb.trans bx) xu ly yy
      ((Nat.add_le_add_left (Nat.mul_le_mul_right Y kb) _).trans (Nat.le_add_left ..))
  have high:|∑k∈Ioc m b,P k|≤T+T:=by
    rw [sum_congr rfl point,sum_sub_distrib]
    exact (abs_sub ..).trans (add_le_add (aux m b 0 U (f y) (f Y) mb le_rfl (Nat.zero_le _) fy fv)
      (aux m b X U y Y mb le_rfl xu yy yl))
  change |∑k∈Ioc a b,P k|≤3*T
  rw [←sum_Ioc_consecutive P am mb]
  apply (abs_add_le ..).trans
  linarith only [low,high]

set_option maxHeartbeats 1200000 in
theorem hurwitz_modular_directed_box {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{p:ℕ},p.Prime → ∀(s:Bool) (a b A B x X y Y D J:ℕ),
    a≤b → b<p → B<p → B≤2*(A+1) → b≤X → B≤Y → x≤X → y≤Y → 0<D → D≤p^3 → 0<J → b*D≤J*(A+1) →
    ∀S:Finset ℤ,(∀n∈S,0<n.natAbs ∧ n.natAbs≤D) →
    (∑n∈S,∑l∈Ioc A B,|∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y|) ≤
       K*(p:ℝ)^ε*hurwitzModularGeometry B b (2*Y:ℕ) D J:=by
  have he:0<ε/2:=by positivity
  obtain ⟨C,cp,h⟩:=hurwitz_modular_directed_row he
  obtain ⟨M,mp,tau⟩:=hurwitz_modular_tau he
  refine ⟨9*M*(4*C+8),by positivity,?_⟩
  intro p hp s a b A B x X y Y D J ab bp bp' dy bx By xx yy dp dl jp width S sd
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
  let R:ℝ:=(J:ℝ)*B*sqrt B*sqrt D+(b:ℝ)*(2*Y:ℕ)/J+(((2*Y:ℕ):ℝ)+b)*D
  have r0:0≤R:=by dsimp only [R];positivity
  have each (n:ℤ) (hn:n∈S):
      (∑l∈Ioc A B,|∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y|)≤
       3*(M*(p:ℝ)^(ε/2)*((4*C+8)*(p:ℝ)^(ε/2)*R)):=by
    obtain ⟨np,nd⟩:=sd n hn
    have col (l:ℕ) (hl:l∈Ioc A B):
       |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y|≤
       3*((n.natAbs.divisors.card:ℝ)^3*hurwitzModularCost C (ε/2) l b (2*Y) n.natAbs J):=by
      obtain ⟨al,lb⟩:=mem_Ioc.mp hl
      exact h hp (Nat.zero_lt_of_lt al) (lb.trans_lt bp') np s a b x X (max y l) Y J ab bp bx xx (le_max_right ..) (max_le yy (lb.trans By)) jp
        ((Nat.mul_le_mul_left b nd).trans (width.trans (Nat.mul_le_mul_left J al)))
    apply (sum_le_sum col).trans
    rw [←mul_sum,←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (mul_le_mul_of_nonneg_left (sum_cost cp he hp.pos bp'.le dy nd b (2*Y) J jp) (by positivity)).trans
    exact mul_le_mul_of_nonneg_right (tau p _ np (nd.trans dl)) (by positivity)
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hurwitz_modular_layer_card dp S (fun n hn=>(sd n hn).2)) (by positivity)).trans_eq
  have id:(p:ℝ)^ε=(p:ℝ)^(ε/2)*(p:ℝ)^(ε/2):=by rw [←rpow_add pr];congr 1;ring
  rw [id];dsimp only [hurwitzModularGeometry,R];ring

set_option maxHeartbeats 1200000 in
theorem hurwitz_modular_directed_power {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{p:ℕ},p.Prime → ∀(s:Bool) (a b A B x X y Y D:ℕ),
    a≤b → b<p → B<p → B≤2*(A+1) → b≤X → B≤Y → x≤X → y≤Y → 0<D → D≤p^3 →
    ∀{R Z:ℝ},1≤R → 0≤Z →
    let T:ℝ:=(p:ℝ)^(1/14:ℝ)
    (B:ℝ)≤R*T^7 → (b:ℝ)≤R*T^9 → 2*(Y:ℝ)≤R*T^9 → (D:ℝ)≤R*T →
    (D:ℝ)*p≤R*Z*T → (D:ℝ)*b*(2*(Y:ℝ))≤R*Z → (b:ℝ)*D≤R*T*((A:ℝ)+1) →
    ∀S:Finset ℤ,(∀n∈S,0<n.natAbs ∧ n.natAbs≤D) →
    (∑n∈S,∑l∈Ioc A B,|∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y|) ≤
       K*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,cp,h⟩:=hurwitz_modular_directed_box ee
  refine ⟨5*C,by positivity,?_⟩
  intro p hp s a b A B x X y Y D ab bp bp' dy bx By xx yy dp dl R Z r1 z0 T B7 b9 Y9 d1 scale area width S sd
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
  have rp:0<R:=zero_lt_one.trans_le r1
  have t1:1≤T:=one_le_rpow (show (1:ℝ)≤p by exact_mod_cast hp.one_le) (by norm_num)
  have tp:0<T:=zero_lt_one.trans_le t1
  let J:=⌈R*T⌉₊
  have tj:R*T≤(J:ℝ):=Nat.le_ceil _
  have jlo:T≤(J:ℝ):=(le_mul_of_one_le_left tp.le r1).trans tj
  have jhi:(J:ℝ)≤2*R*T:=by
    apply (Nat.ceil_lt_add_one (mul_pos rp tp).le).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le r1 t1]
  have jp:0<J:=Nat.cast_pos (α:=ℝ) |>.mp (tp.trans_le jlo)
  have w:b*D≤J*(A+1):=by
    exact_mod_cast width.trans (mul_le_mul_of_nonneg_right tj (show 0≤(A:ℝ)+1 by positivity))
  have t14:T^14=(p:ℝ):=by
    dsimp only [T];rw [←rpow_mul_natCast pp.le,show (1/14:ℝ)*(14:ℕ)=1 by norm_num,rpow_one]
  have u:=hurwitz_modular_geometry_bound (Nat.cast_nonneg B) (Nat.cast_nonneg b) (Nat.cast_nonneg (2*Y:ℕ))
    (Nat.cast_nonneg D) r1 t1 z0 B7 b9 (by push_cast;exact Y9) d1 jlo jhi (by rw [t14];exact scale) (by push_cast;exact area)
  apply (h hp s a b A B x X y Y D J ab bp bp' dy bx By xx yy dp dl jp w S sd).trans
  apply (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq
  rw [rpow_add pp,rpow_neg pp.le]
  dsimp only [T];ring

end YoungWu

namespace YoungWu

set_option maxHeartbeats 850000 in
theorem hurwitz_modular_vanish {p k l x X y Y:ℕ} {n:ℤ} (s:Bool) (lp:0<l)
    (miss:X*l+Y*k<p*n.natAbs):
    hurwitzModularPrimeError p k l n s x X y Y=0:=by
  let m:ℤ:=(p:ℤ)*n
  have out:X*l+Y*k < m.natAbs:=by simpa only [m,Int.natAbs_mul,Int.natAbs_natCast] using miss
  have outside:(X:ℤ)*l+(Y:ℤ)*k < m ∨ m< -((X:ℤ)*l+(Y:ℤ)*k):=by
    have e:((X*l+Y*k:ℕ):ℤ)<(m.natAbs:ℤ):=by exact_mod_cast out
    push_cast at e
    omega
  have empty:hurwitzPrimitiveDeterminantPoints k l m s x X y Y=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨h,j⟩ hz
    obtain ⟨_,hh,_,_,jj,_,eq⟩:=(points_iff ..).mp hz
    have hl:(l:ℤ)*h≤(l:ℤ)*X:=by exact_mod_cast Nat.mul_le_mul_left l hh
    have jk:(k:ℤ)*j≤(k:ℤ)*Y:=by exact_mod_cast Nat.mul_le_mul_left k jj
    have h0:0≤(l:ℤ)*h:=by positivity
    have j0:0≤(k:ℤ)*j:=by positivity
    cases s <;> simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true] at eq
    all_goals rcases outside with h|h <;> linarith only [h,eq,hl,jk,h0,j0]
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  have length:hurwitzDeterminantLength k l m s x X y Y=0:=by
    unfold hurwitzDeterminantLength hurwitzDeterminantUpper hurwitzDeterminantLower
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases outside with gt|lt
    · apply (min_le_left ..).trans
      apply le_max_of_le_right
      apply (le_div_iff₀ lr).mpr
      have g:(X:ℝ)*l+(Y:ℝ)*k < m :=by exact_mod_cast gt
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        linarith only [g,show 0≤(Y:ℝ)*k by positivity,show 0≤(k:ℝ)*y by positivity]
    · apply (min_le_right ..).trans
      apply le_max_of_le_left
      apply (div_le_iff₀ lr).mpr
      have g:(m:ℝ)< -((X:ℝ)*l+(Y:ℝ)*k):=by exact_mod_cast lt
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        linarith only [g,show 0≤(x:ℝ)*l by positivity,show 0≤(X:ℝ)*l by positivity,
          show 0≤(Y:ℝ)*k by positivity,show 0≤(k:ℝ)*y by positivity]
  unfold hurwitzModularPrimeError
  rw [empty,length];simp

set_option maxHeartbeats 850000 in
theorem hurwitz_modular_density_comm (n k l:ℕ):
    hurwitzDeterminantDensity n k l=hurwitzDeterminantDensity n l k:=by
  unfold hurwitzDeterminantDensity
  rw [sum_comm]
  apply sum_congr rfl;intro d _;apply sum_congr rfl;intro e _
  dsimp only
  rw [Nat.gcd_comm,mul_comm e d,mul_comm (ArithmeticFunction.moebius e:ℝ) (ArithmeticFunction.moebius d:ℝ)]

set_option maxHeartbeats 850000 in
private theorem transposed_points (k l:ℕ) (m:ℤ) (s:Bool) (x X y Y:ℕ):
    (hurwitzPrimitiveDeterminantPoints k l m s x X y Y).card=
    (hurwitzPrimitiveDeterminantPoints l k (if s then m else -m) s y Y x X).card:=by
  refine card_bij' (fun z _=>z.swap) (fun z _=>z.swap) ?_ ?_ ?_ ?_
  · rintro ⟨h,j⟩ hz
    obtain ⟨a,b,c,d,e,f,g⟩:=(points_iff ..).mp hz
    apply (points_iff ..).mpr
    refine ⟨d,e,f,a,b,c,?_⟩
    cases s <;> simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;>
      linarith only [g]
  · rintro ⟨j,h⟩ hz
    obtain ⟨a,b,c,d,e,f,g⟩:=(points_iff ..).mp hz
    apply (points_iff ..).mpr
    refine ⟨d,e,f,a,b,c,?_⟩
    cases s <;> simp only [hurwitzDeterminantForm,hurwitzDetSign,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;>
      linarith only [g]
  · intro z _;exact Prod.swap_swap z
  · intro z _;exact Prod.swap_swap z

set_option maxHeartbeats 850000 in
theorem hurwitz_modular_transpose_error {p k l x X y Y:ℕ} (kp:0<k) (lp:0<l) (s:Bool) (n:ℤ)
    (xx:x≤X) (yy:y≤Y):
    hurwitzModularPrimeError p k l n s x X y Y=
    hurwitzModularPrimeError p l k (if s then n else -n) s y Y x X:=by
  have m:(p:ℤ)*(if s then n else -n)=(if s then (p:ℤ)*n else -((p:ℤ)*n)):=by split <;> simp
  have nat:(if s then n else -n).natAbs=n.natAbs:=by split <;> simp
  have i:(((if s then (p:ℤ)*n else -((p:ℤ)*n)):ℤ):ℝ)=(if s then (((p:ℤ)*n:ℤ):ℝ) else -(((p:ℤ)*n:ℤ):ℝ)):=by split <;> simp
  have t:=hurwitz_modular_transpose (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr lp) (((p:ℤ)*n:ℤ):ℝ) s
    (Nat.cast_le.mpr xx) (Nat.cast_le.mpr yy)
  unfold hurwitzNormalizedChord at t
  unfold hurwitzModularPrimeError
  rw [transposed_points,m,nat,hurwitz_modular_density_comm,i,mul_div_assoc,mul_div_assoc,t]

set_option maxHeartbeats 850000 in
noncomputable def hurwitzModularSum (p:ℕ) (s:Bool) (a b A B x X y Y N:ℕ):ℝ:=
  ∑k∈Ioc a b,∑l∈Ioc A B,∑n∈hurwitzCompactLevels N,
    hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y

set_option maxHeartbeats 850000 in
theorem hurwitz_modular_swap_sum (p:ℕ) (s:Bool) {a b A B x X y Y N:ℕ}
    (bx:b≤X) (By:B≤Y) (xx:x≤X) (yy:y≤Y):
    hurwitzModularSum p s a b A B x X y Y N=hurwitzModularSum p s A B a b y Y x X N:=by
  unfold hurwitzModularSum
  rw [sum_comm]
  apply sum_congr rfl;intro l hl;apply sum_congr rfl;intro k hk
  obtain ⟨ak,kb⟩:=mem_Ioc.mp hk;obtain ⟨al,lB⟩:=mem_Ioc.mp hl
  let f (n:ℤ):=if s then n else -n
  have inv (n:ℤ): f (f n)=n:=by cases s <;> simp [f]
  have mem (n:ℤ) (hn:n∈hurwitzCompactLevels N):f n∈hurwitzCompactLevels N:=by
    simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn ⊢
    dsimp only [f];split <;> omega
  apply sum_bij' (fun n _=>f n) (fun n _=>f n) mem mem (fun n _=>inv n) (fun n _=>inv n)
  intro n _
  exact hurwitz_modular_transpose_error (Nat.zero_lt_of_lt ak) (Nat.zero_lt_of_lt al) s n
    (max_le xx (kb.trans bx)) (max_le yy (lB.trans By))

set_option maxHeartbeats 850000 in
theorem hurwitz_modular_reduce (p:ℕ) (s:Bool) (a b A B x X y Y N D:ℕ)
    (dn:D≤N) (cap:X*B+Y*b<p*(D+1)):
    hurwitzModularSum p s a b A B x X y Y N=hurwitzModularSum p s a b A B x X y Y D:=by
  unfold hurwitzModularSum
  apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
  symm
  apply sum_subset
  · intro n hn;simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn ⊢;omega
  · intro n hn h
    apply hurwitz_modular_vanish s (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)
    have e:D+1≤n.natAbs:=by simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn h;omega
    exact (Nat.add_le_add (Nat.mul_le_mul_left X (mem_Ioc.mp hl).2)
      (Nat.mul_le_mul_left Y (mem_Ioc.mp hk).2)).trans_lt (cap.trans_le (Nat.mul_le_mul_left p e))

end YoungWu

open Real
namespace YoungWu

set_option maxHeartbeats 900000 in
structure HurwitzModularScale (p R T Z b B X Y:ℝ):Prop where
  t1 : 1≤T
  tp : T^14=p
  r1 : 1≤R
  zp : 0<Z
  product : Z^2=X*b*(Y*B)
  bp : 0<b
  Bp : 0<B
  bx : b≤X
  By : B≤Y
  first : X*b≤R*p
  second : Y*B≤R*p
  order : b*Y≤X*B

namespace HurwitzModularScale
variable {p R T Z b B X Y:ℝ} (h:HurwitzModularScale p R T Z b B X Y)
include h

set_option maxHeartbeats 900000 in
theorem base :
    0<p ∧ 0<T ∧ 0<R ∧ Z≤R*p ∧ b≤R*T^7 ∧ B≤R*T^7:=by
  have t:0<T:=zero_lt_one.trans_le h.t1
  have r:0<R:=zero_lt_one.trans_le h.r1
  have pp:0<p:=h.tp ▸ pow_pos t 14
  have b0:=h.bp
  have l0:=h.Bp
  have y:=h.Bp.trans_le h.By
  have x:=h.bp.trans_le h.bx
  have sq:R*p≤(R*T^7)^2:=by
    rw [mul_pow,←pow_mul,show 7*2=14 by decide,h.tp]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h.r1 (by decide:2≠0)) pp.le
  refine ⟨pp,t,r,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h.product,pow_two (R*p)]
    exact mul_le_mul h.first h.second (by positivity) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right h.bx b0.le).trans (h.first.trans sq)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right h.By l0.le).trans (h.second.trans sq)

set_option maxHeartbeats 900000 in
private theorem independent {S Q U V:ℝ} (sp:0<S) (qp:0<Q) (up:0<U) (vu:U≤V)
    (area:S*Q≤R*p) (id:Z^2=S*Q*(V*U)):
    S*Q*U*T≤R*Z*p:=by
  obtain ⟨pp,tp,rp,_,_,_⟩:=h.base
  have zp:=h.zp
  have st:T^2≤p:=h.tp ▸ pow_le_pow_right₀ h.t1 (by decide:2≤14)
  have bnd:S*Q*T^2≤R^2*p^2:=by
    apply (mul_le_mul area st (sq_nonneg _) (by positivity)).trans
    calc
      _ = R*p^2:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_self_pow₀ h.r1 (by decide:2≠0)) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (S*Q*T^2)*(S*Q*(U*U)):=by ring
    _ ≤ (R^2*p^2)*(S*Q*(V*U)):=by gcongr
    _ = _:=by rw [←id];ring

set_option maxHeartbeats 900000 in
theorem far (sep:4*b*Y*T≤Z):
    4*b*Y<X*B ∧ b*(Y+B+B*(X+Y)/p)≤3*R*Z/T:=by
  obtain ⟨pp,tp,rp,_,_,_⟩:=h.base
  have b0:=h.bp
  have l0:=h.Bp
  have y:=h.Bp.trans_le h.By
  have x:=h.bp.trans_le h.bx
  have zp:=h.zp
  have lo:4*b*Y≤Z:=(le_mul_of_one_le_right (by positivity) h.t1).trans sep
  have cross:4*b*Y<X*B:=by
    apply lt_of_mul_lt_mul_right _ (mul_pos b0 y).le
    calc
      _ < (4*b*Y)^2:=by linarith only [show 0<b^2*Y^2 by positivity]
      _ ≤ Z^2:=pow_le_pow_left₀ (by positivity) lo 2
      _ = _:=by rw [h.product];ring
  have e:=h.independent x b0 l0 h.By h.first h.product
  have f:=h.independent y l0 b0 h.bx h.second (h.product.trans (mul_comm ..))
  have main:b*(Y+B)*T≤R*Z:=by
    apply le_trans _ (le_mul_of_one_le_left zp.le h.r1)
    linarith only [sep,mul_le_mul_of_nonneg_left h.By (mul_pos b0 tp).le,show 0≤b*Y*T by positivity]
  refine ⟨cross,?_⟩
  apply (le_div_iff₀ tp).mpr
  apply le_of_mul_le_mul_right _ pp
  rw [show b*(Y+B+B*(X+Y)/p)*T*p=b*(Y+B)*T*p+X*b*B*T+Y*B*b*T by field_simp;ring]
  linarith only [e,f,mul_le_mul_of_nonneg_right main pp.le]

set_option maxHeartbeats 900000 in
theorem near {D A:ℝ} (d0:0≤D) (dn:D*p≤X*B+Y*b) (dy:B≤2*A) (near:Z≤4*b*Y*T):
    D≤8*R*T ∧ D*p≤8*R*Z*T ∧ D*b*(2*Y)≤8*R*Z ∧ b*D≤8*R*T*A ∧
    (2*Y≤8*R*T^9 ∨ D*b*B≤R*Z/T):=by
  obtain ⟨pp,tp,rp,zp,b7,B7⟩:=h.base
  have b0:=h.bp
  have l0:=h.Bp
  have y:=h.Bp.trans_le h.By
  have x:=h.bp.trans_le h.bx
  have z:=h.zp
  have ap:0<A:=by linarith only [dy,l0]
  have d:D*p≤2*X*B:=by linarith only [dn,h.order]
  have f:X*B≤4*Z*T:=by
    apply le_of_mul_le_mul_right _ (mul_pos b0 y)
    calc
      _ = Z*Z:=by rw [←pow_two,h.product];ring
      _ ≤ Z*(4*b*Y*T):=mul_le_mul_of_nonneg_left near z.le
      _ = _:=by ring
  have sc:D*p≤8*Z*T:=by linarith only [d,f]
  have bd:b*D≤2*R*B:=by
    apply le_of_mul_le_mul_right _ pp
    linarith only [mul_le_mul_of_nonneg_left d b0.le,mul_le_mul_of_nonneg_right h.first l0.le]
  have area:D*b*Y≤2*R*Z:=by
    apply le_of_mul_le_mul_right _ pp
    linarith only [mul_le_mul_of_nonneg_right d (mul_pos b0 y).le,mul_le_mul_of_nonneg_right zp z.le,h.product]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ pp
    linarith only [sc,mul_le_mul_of_nonneg_right zp tp.le]
  · linarith only [sc,le_mul_of_one_le_left (show 0≤Z*T by positivity) h.r1]
  · linarith only [area,show 0≤R*Z by positivity]
  · linarith only [bd,mul_le_mul_of_nonneg_left dy rp.le,le_mul_of_one_le_right (show 0≤R*A by positivity) h.t1,
      show 0≤R*A by positivity]
  · by_cases v:2*Y≤8*R*T^9
    · exact Or.inl v
    right
    have u:B*T≤Y/2:=by
      have bt:=mul_le_mul_of_nonneg_right B7 tp.le
      have t89:T^8≤T^9:=pow_le_pow_right₀ h.t1 (by decide)
      linarith only [bt,mul_le_mul_of_nonneg_left t89 rp.le,lt_of_not_ge v,show 0≤R*T^9 by positivity]
    apply (le_div_iff₀ tp).mpr
    linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg d0 b0.le),area]

end HurwitzModularScale

end YoungWu

open Real Finset
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 1000000 in
theorem hurwitz_modular_compact_cap {p b B X Y:ℕ} (hp:p.Prime) (bp:b<p) (Bp:B<p)
    (xp:X≤p^2) (yp:Y≤p^2):X*B+Y*b≤p*p^3:=by
  calc
    _ ≤ p^2*p+p^2*p:=Nat.add_le_add (Nat.mul_le_mul xp Bp.le) (Nat.mul_le_mul yp bp.le)
    _ = 2*p^3:=by ring
    _ ≤ _:=Nat.mul_le_mul_right _ hp.two_le

set_option maxHeartbeats 1000000 in
private theorem layer_bound (D:ℕ) (n:ℤ) (hn:n∈hurwitzCompactLevels D):
    0<n.natAbs ∧ n.natAbs≤D:=by
  simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn
  omega

set_option maxHeartbeats 1000000 in
private theorem abs_layers (p:ℕ) (s:Bool) (a b A B x X y Y D:ℕ):
    |hurwitzModularSum p s a b A B x X y Y D|≤
      ∑n∈hurwitzCompactLevels D,∑l∈Ioc A B,
        |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y|:=by
  unfold hurwitzModularSum
  rw [sum_comm (s:=Ioc a b) (t:=Ioc A B)]
  simp_rw [sum_comm (s:=Ioc a b) (t:=hurwitzCompactLevels D)]
  rw [sum_comm (s:=Ioc A B) (t:=hurwitzCompactLevels D)]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum (fun _ _=>abs_sum_le_sum_abs ..)

set_option maxHeartbeats 1000000 in
theorem hurwitz_modular_thin {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},p.Prime → ∀(s:Bool) (a b A B x X y Y D:ℕ),b<p → B<p → 0<D →
    |hurwitzModularSum p s a b A B x X y Y D|≤C*(p:ℝ)^ε*((D:ℝ)*b*B):=by
  obtain ⟨W,w0,tau⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/2 by positivity)
  refine ⟨6*W^2,by positivity,?_⟩
  intro p hp s a b A B x X y Y D bp Bp dp
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
  let U:=W*(p:ℝ)^(ε/2)
  have u0:0≤U:=by dsimp only [U];positivity
  have t {k:ℕ} (kp:0<k) (kl:k<p):(k.divisors.card:ℝ)≤U:=
    (tau k kp.ne').trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr kl.le) (by positivity)) w0.le)
  apply (abs_layers ..).trans
  trans ∑_n∈hurwitzCompactLevels D,∑_l∈Ioc A B,∑_k∈Ioc a b,2*U*U
  · apply sum_le_sum;intro n _;apply sum_le_sum;intro l hl
    have lp:=Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
    have ll:=(mem_Ioc.mp hl).2.trans_lt Bp
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum;intro k hk
    have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
    have kl:=(mem_Ioc.mp hk).2.trans_lt bp
    apply (hurwitz_primitive_determinant_prefix hp (Nat.not_dvd_of_pos_of_lt kp kl)
      (Nat.not_dvd_of_pos_of_lt lp ll) kp lp n s (max x k) X (max y l) Y).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (t kp kl) (by norm_num)) (t lp ll) (by positivity) (by positivity)
  · have card:=hurwitz_modular_layer_card dp (hurwitzCompactLevels D) (fun n h=>(layer_bound D n h).2)
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    calc
      _ ≤ 3*(D:ℝ)*((B:ℝ)*((b:ℝ)*(2*U*U))):=by gcongr <;> exact Nat.sub_le ..
      _ = _:=by
        have pw:(p:ℝ)^ε=(p:ℝ)^(ε/2)*(p:ℝ)^(ε/2):=by rw [←rpow_add pp];congr 1;ring
        dsimp only [U];rw [pw];ring

set_option maxHeartbeats 1000000 in
private theorem oriented {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) [Fact p.Prime] (s:Bool) (a b A B x X y Y:ℕ),
      a≤b → b<p → B<p → B≤2*(A+1) → X≤2*(x+1) →
      b≤X → B≤Y → x≤X → y≤Y → X≤p^2 → Y≤p^2 →
      ∀{R Z:ℝ},HurwitzModularScale p R ((p:ℝ)^(1/14:ℝ)) Z b B X Y →
      |hurwitzModularSum p s a b A B x X y Y (p^3)|≤K*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,far⟩:=hurwitz_modular_far ep
  obtain ⟨L,l0,near⟩:=hurwitz_modular_directed_power ep
  obtain ⟨M,m0,thin⟩:=hurwitz_modular_thin ep
  let K:=3*C+8^4*L+M
  have k0:0≤K:=by dsimp only [K];positivity
  refine ⟨K,k0,?_⟩
  intro p inst s a b A B x X y Y ab bp Bp dy dx bx By xx yy xp yp R Z h
  have hp:p.Prime:=inst.out
  let T:ℝ:=(p:ℝ)^(1/14:ℝ)
  obtain ⟨pp,tp,rp,zr,b7,B7⟩:=h.base
  have zp:=h.zp
  have w:0≤(p:ℝ)^(-(1/14)+ε:ℝ):=by positivity
  have cap:=hurwitz_modular_compact_cap hp bp Bp xp yp
  have r4:R≤R^4:=le_self_pow₀ h.r1 (by decide:4≠0)
  have endbound {A:ℝ} (a0:0≤A) (ak:A≤K):
      A*(p:ℝ)^ε*(R*Z/T)≤K*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    calc
      _ = A*R*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by rw [rpow_add pp,rpow_neg pp.le];dsimp only [T];ring
      _ ≤ _:=by gcongr
  by_cases sep:4*(b:ℝ)*Y*T≤Z
  · obtain ⟨cross,cost⟩:=h.far sep
    have nat:4*b*Y<X*B:=by exact_mod_cast cross
    have gap:b*Y<(A+1)*(x+1):=by
      have g:=nat.trans_le (Nat.mul_le_mul dx dy)
      apply Nat.lt_of_mul_lt_mul_left (a:=4)
      convert g using 1 <;> ring
    have sep' (k:ℕ) (hk:k∈Ioc a b) (l:ℕ) (hl:l∈Ioc A B):k*Y<l*(max x k+1):=
      (Nat.mul_le_mul_right Y (mem_Ioc.mp hk).2).trans_lt (gap.trans_le
        (Nat.mul_le_mul (mem_Ioc.mp hl).1 (Nat.succ_le_succ (le_max_left ..))))
    apply (far s a b A B X Y (p^3) (fun k=>max x k) (fun l=>max y l) bp Bp dy
      (fun k hk=>max_le xx ((mem_Ioc.mp hk).2.trans bx)) (fun l hl=>max_le yy ((mem_Ioc.mp hl).2.trans By))
      sep' cap).trans
    apply le_trans _ (endbound (A:=3*C) (by positivity) (by dsimp only [K];linarith [show 0≤8^4*L by positivity]))
    apply le_trans _ (show C*(p:ℝ)^ε*(3*R*Z/T)=(3*C)*(p:ℝ)^ε*(R*Z/T) by ring).le
    rw [mul_assoc (C*(p:ℝ)^ε)]
    exact mul_le_mul_of_nonneg_left cost (by positivity)
  let D:=(X*B+Y*b)/p
  have dn:p*D≤X*B+Y*b:=Nat.mul_div_le ..
  have ds:D≤p^3:=Nat.le_of_mul_le_mul_left (dn.trans cap) hp.pos
  have up:X*B+Y*b<p*(D+1):=by rw [Nat.mul_comm p (D+1)];exact (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self D)
  rw [hurwitz_modular_reduce p s a b A B x X y Y _ D ds up]
  by_cases dd:D=0
  · have z:hurwitzCompactLevels D=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn;have:=layer_bound D n hn;omega
    simp only [hurwitzModularSum,z,sum_empty,sum_const_zero,abs_zero];positivity
  have dp:=Nat.pos_of_ne_zero dd
  have dr:(D:ℝ)*p≤(X:ℝ)*B+(Y:ℝ)*b:=by rw [mul_comm];exact_mod_cast dn
  have db:(B:ℝ)≤2*((A:ℝ)+1):=by exact_mod_cast dy
  obtain ⟨d1,scale,area,width,cap'⟩:=h.near (Nat.cast_nonneg D) dr db (le_of_not_ge sep)
  rcases cap' with ok|tight
  · have r1:1≤8*R:=by linarith [h.r1]
    have upper:(B:ℝ)≤8*R*T^7:=by linarith only [B7,show 0≤R*T^7 by positivity]
    have small:(b:ℝ)≤8*R*T^9:=by
      have t79:T^7≤T^9:=pow_le_pow_right₀ h.t1 (by decide)
      linarith only [b7,mul_le_mul_of_nonneg_left t79 rp.le,show 0≤R*T^9 by positivity]
    apply (abs_layers ..).trans
    apply (near hp s a b A B x X y Y D ab bp Bp dy bx By xx yy dp ds r1 zp.le
      upper small ok d1 scale area width (hurwitzCompactLevels D) (layer_bound D)).trans
    have lk:8^4*L≤K:=by dsimp only [K];linarith
    calc
      _ = (8^4*L)*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by ring
      _ ≤ _:=by gcongr
  · apply (thin hp s a b A B x X y Y D bp Bp dp).trans
    exact (mul_le_mul_of_nonneg_left tight (by positivity)).trans
      (endbound m0 (by dsimp only [K];linarith [show 0≤8^4*L by positivity]))

set_option maxHeartbeats 1000000 in
theorem hurwitz_modular_all {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) [Fact p.Prime] (s:Bool) (a b A B x X y Y:ℕ),
      a<b → A<B → b<p → B<p → b≤2*(a+1) → B≤2*(A+1) → X≤2*(x+1) → Y≤2*(y+1) →
      b≤X → B≤Y → x≤X → y≤Y → X≤p^2 → Y≤p^2 →
      ∀{R Z:ℝ},1≤R → 0<Z → Z^2=(X:ℝ)*b*((Y:ℝ)*B) → (X:ℝ)*b≤R*p → (Y:ℝ)*B≤R*p →
      |hurwitzModularSum p s a b A B x X y Y (p^3)|≤K*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨K,kp,h⟩:=oriented ep
  refine ⟨K,kp,?_⟩
  intro p inst s a b A B x X y Y ab AB bp Bp da dA dx dy bx By xx yy xp yp R Z r1 zp id fst snd
  have hp:p.Prime:=inst.out
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
  have t1:1≤(p:ℝ)^(1/14:ℝ):=one_le_rpow (by exact_mod_cast hp.one_le) (by norm_num)
  have t14:((p:ℝ)^(1/14:ℝ))^14=(p:ℝ):=by rw [←rpow_mul_natCast pp.le,show (1/14:ℝ)*(14:ℕ)=1 by norm_num,rpow_one]
  have b0:=Nat.cast_pos (α:=ℝ).mpr (Nat.zero_lt_of_lt ab)
  have B0:=Nat.cast_pos (α:=ℝ).mpr (Nat.zero_lt_of_lt AB)
  rcases le_total ((b:ℝ)*Y) ((X:ℝ)*B) with u|u
  · exact h p s a b A B x X y Y ab.le bp Bp dA dx bx By xx yy xp yp
      ⟨t1,t14,r1,zp,id,b0,B0,Nat.cast_le.mpr bx,Nat.cast_le.mpr By,fst,snd,u⟩
  · rw [hurwitz_modular_swap_sum p s bx By xx yy]
    exact h p s A B a b y Y x X AB.le Bp bp da dy By bx yy xx yp xp
      ⟨t1,t14,r1,zp,id.trans (mul_comm ..),B0,b0,Nat.cast_le.mpr By,Nat.cast_le.mpr bx,snd,fst,
        by rw [mul_comm (B:ℝ),mul_comm (Y:ℝ)];exact u⟩

set_option maxHeartbeats 1000000 in
private theorem void_prime {p k l x X y Y:ℕ} {n:ℤ} (s:Bool) (lp:0<l)
    (bad:X≤x ∨ Y≤y):
    hurwitzModularPrimeError p k l n s x X y Y=0:=by
  have off:hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    simp only [hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,mem_Ioc] at hz
    omega
  have len:hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y=0:=by
    unfold hurwitzDeterminantLength hurwitzDeterminantUpper hurwitzDeterminantLower
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases bad with a|b
    · exact (min_le_left ..).trans ((Nat.cast_le.mpr a).trans (le_max_left ..))
    · apply (min_le_right ..).trans
      apply le_max_of_le_right
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply add_le_add le_rfl
      have t:(k:ℝ)*Y≤(k:ℝ)*y:=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (Nat.cast_nonneg k)
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact t
      · exact neg_le_neg t
  rw [hurwitzModularPrimeError,off,len];simp

set_option maxHeartbeats 1000000 in
private theorem trim_sum (p:ℕ) (s:Bool) (a b A B x X y Y N:ℕ):
    hurwitzModularSum p s a b A B x X y Y N=
    hurwitzModularSum p s a (min b X) A (min B Y) x X y Y N:=by
  unfold hurwitzModularSum
  symm
  have sub (a b X:ℕ):Ioc a (min b X)⊆Ioc a b:=fun k hk=>mem_Ioc.mpr
    ⟨(mem_Ioc.mp hk).1,((mem_Ioc.mp hk).2.trans (min_le_left ..))⟩
  trans ∑k∈Ioc a (min b X),∑l∈Ioc A B,∑n∈hurwitzCompactLevels N,
    hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y
  · apply sum_congr rfl;intro k _
    apply sum_subset (sub A B Y);intro l hl no
    have yl:Y≤l:=by simp only [mem_Ioc] at hl no;omega
    exact sum_eq_zero (fun n _=>void_prime s (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)
      (Or.inr (yl.trans (le_max_right ..))))
  · apply sum_subset (sub a b X);intro k hk no
    have xk:X≤k:=by simp only [mem_Ioc] at hk no;omega
    exact sum_eq_zero (fun l hl=>sum_eq_zero (fun n _=>void_prime s (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)
      (Or.inl (xk.trans (le_max_right ..)))))

set_option maxHeartbeats 1000000 in
theorem hurwitz_modular_prefix {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) [Fact p.Prime] (s:Bool) (a b A B x X y Y:ℕ),
      b<p → B<p → b≤2*(a+1) → B≤2*(A+1) → X≤2*(x+1) → Y≤2*(y+1) →
      x≤X → y≤Y → X≤p^2 → Y≤p^2 →
      ∀{R Z:ℝ},1≤R → 0≤Z → (X:ℝ)*b*((Y:ℝ)*B)≤Z^2 → (X:ℝ)*b≤R*p → (Y:ℝ)*B≤R*p →
      |hurwitzModularSum p s a b A B x X y Y (p^3)|≤K*R^4*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨K,kp,h⟩:=hurwitz_modular_all ep
  refine ⟨K,kp,?_⟩
  intro p _ s a b A B x X y Y bp Bp da dA dx dy xx yy xp yp R Z r1 z0 id fst snd
  rw [trim_sum]
  have rp:0<R:=zero_lt_one.trans_le r1
  by_cases ax:a < min b X
  case neg =>
    rw [hurwitzModularSum,Ioc_eq_empty ax,sum_empty,abs_zero];positivity
  by_cases ay:A < min B Y
  case neg =>
    simp only [hurwitzModularSum,Ioc_eq_empty ay,sum_empty,sum_const_zero,abs_zero]
    positivity
  have ax0:=Nat.zero_lt_of_lt ax
  have ay0:=Nat.zero_lt_of_lt ay
  have x0:0<X:=ax0.trans_le (min_le_right ..)
  have y0:0<Y:=ay0.trans_le (min_le_right ..)
  let V:ℝ:=(X:ℝ)*(min b X:ℕ)*((Y:ℝ)*(min B Y:ℕ))
  have v:0<V:=by dsimp only [V];positivity
  have eb:min b X≤b:=min_le_left ..
  have eB:min B Y≤B:=min_le_left ..
  have vz:sqrt V≤Z:=(sqrt_le_left z0).mpr (le_trans (by dsimp only [V];gcongr <;> omega) id)
  apply (h p s a (min b X) A (min B Y) x X y Y ax ay (eb.trans_lt bp) (eB.trans_lt Bp)
    (eb.trans da) (eB.trans dA) dx dy (min_le_right ..) (min_le_right ..) xx yy xp yp r1
    (sqrt_pos.mpr v) (sq_sqrt v.le) ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr eb) (Nat.cast_nonneg _)).trans fst)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr eB) (Nat.cast_nonneg _)).trans snd)).trans
  gcongr

end YoungWu
end

-- ModularAtoms
section
open Real Finset
open scoped Classical
namespace YoungWu
open private recover from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

set_option maxHeartbeats 650000 in
noncomputable def hurwitzModularCell (p k l:ℕ) (n:ℤ) (s:Bool) (h j:ℕ):ℝ:=
  (if h.Coprime k ∧ j.Coprime l ∧ hurwitzDeterminantForm k l s h j=(p:ℤ)*n then (1:ℝ) else 0)-
  hurwitzDeterminantDensity n.natAbs k l/k*
    hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s (h-1:ℕ) h (j-1:ℕ) j

set_option maxHeartbeats 650000 in
noncomputable def hurwitzModularAtom (p:ℕ) (s:Bool) (k l h j:ℕ):ℝ:=
  if k<h ∧ l<j then ∑n∈hurwitzCompactLevels (p^3),hurwitzModularCell p k l n s h j else 0

set_option maxHeartbeats 650000 in
private theorem telescope {x X:ℕ} (xx:x≤X) (f:ℕ→ℝ):
    ∑h∈Ioc x X,(f h-f (h-1))=f X-f x:=by
  induction X,xx using Nat.le_induction with
  | base => simp [Finset.Ioc_eq_empty_of_le (le_rfl : x ≤ x)]
  | succ X le ih => rw [sum_Ioc_succ_top le,ih,Nat.add_sub_cancel];ring

set_option maxHeartbeats 650000 in
private theorem chord_cells {k l:ℕ} (kp:0<k) (lp:0<l) (m:ℤ) (s:Bool) (x X y Y:ℕ):
    (∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzDeterminantLength k l m s (h-1:ℕ) h (j-1:ℕ) j)=
      hurwitzDeterminantLength k l m s x X y Y:=by
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  by_cases xx:x≤X
  case neg =>
    rw [Ioc_eq_empty (by omega),sum_empty]
    symm;apply max_eq_left
    exact sub_nonpos.mpr ((min_le_left ..).trans ((Nat.cast_le.mpr (le_of_not_ge xx)).trans (le_max_left ..)))
  by_cases yy:y≤Y
  case neg =>
    simp only [Ioc_eq_empty (show ¬y<Y by omega),sum_empty,sum_const_zero]
    symm;apply max_eq_left;apply sub_nonpos.mpr
    apply (min_le_right ..).trans
    apply le_max_of_le_right
    apply div_le_div_of_nonneg_right _ lr.le
    apply add_le_add le_rfl
    have t:(k:ℝ)*Y≤(k:ℝ)*y:=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge yy)) kr.le
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact t
    · exact neg_le_neg t
  let P (h j:ℕ) : ℝ := (if s then (1:ℝ) else -1)*
    (max 0 ((l:ℝ)*h-((m:ℝ)+k*(if s then -(j:ℝ) else (j:ℝ))))/((k:ℝ)*l))
  have ramps {a b c d:ℕ} (ab:a≤b) (cd:c≤d):
      hurwitzDeterminantLength k l m s a b c d/k =
        (P b d-P a d)-(P b c-P a c):=by
    change hurwitzNormalizedChord k l m s a b c d=_
    rw [hurwitz_chord_four_ramps kr lr _ _ _ _ _ _ (Nat.cast_le.mpr ab) (Nat.cast_le.mpr cd)]
    cases s <;> simp only [P,Bool.false_eq_true,ite_false,ite_true] <;> ring
  apply (div_left_inj₀ kr.ne').mp
  rw [ramps xx yy,sum_div]
  have row (h:ℕ): (∑j∈Ioc y Y,hurwitzDeterminantLength k l m s (h-1:ℕ) h (j-1:ℕ) j)/k=
      (P h Y-P h y)-(P (h-1) Y-P (h-1) y):=by
    rw [sum_div]
    simp_rw [ramps (Nat.sub_le _ _) (Nat.sub_le _ _)]
    rw [telescope yy (fun j=>P h j-P (h-1) j)]
    ring
  simp_rw [row]
  rw [telescope xx (fun h=>P h Y-P h y)]
  ring

set_option maxHeartbeats 650000 in
private theorem cells {k l:ℕ} (kp:0<k) (lp:0<l) (p:ℕ) (n:ℤ) (s:Bool) (x X y Y:ℕ):
    (∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzModularCell p k l n s h j)=
      hurwitzModularPrimeError p k l n s x X y Y:=by
  unfold hurwitzModularCell hurwitzModularPrimeError
  simp_rw [sum_sub_distrib,←mul_sum]
  rw [chord_cells kp lp]
  congr 1
  · let m:ℤ:=(p:ℤ)*n
    let S:=((Ioc x X)×ˢ(Ioc y Y)).filter
      (fun z=>z.1.Coprime k ∧ z.2.Coprime l ∧ hurwitzDeterminantForm k l s z.1 z.2=m)
    have eq:S=hurwitzPrimitiveDeterminantPoints k l m s x X y Y:=by
      ext z
      simp only [S,hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product]
      tauto
    rw [←sum_product (f:=fun z:ℕ×ℕ=>if z.1.Coprime k ∧ z.2.Coprime l ∧
      hurwitzDeterminantForm k l s z.1 z.2=m then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg (fun T:Finset (ℕ×ℕ)=>(T.card:ℝ)) eq
  · ring

set_option maxHeartbeats 650000 in
private theorem slice {E:Type*} [AddCommMonoid E] (k l x X y Y:ℕ) (f:ℕ→ℕ→E):
    (∑h∈Ioc x X,∑j∈Ioc y Y,if k<h ∧ l<j then f h j else 0)=
      ∑h∈Ioc (max x k) X,∑j∈Ioc (max y l) Y,f h j:=by
  have first: (Ioc x X).filter (fun h=>k<h)=Ioc (max x k) X:=by
    ext h;simp only [mem_filter,mem_Ioc,max_lt_iff];tauto
  have second: (Ioc y Y).filter (fun j=>l<j)=Ioc (max y l) Y:=by
    ext j;simp only [mem_filter,mem_Ioc,max_lt_iff];tauto
  rw [←first,←second,sum_filter]
  apply sum_congr rfl;intro h _
  by_cases kh:k<h
  · simp only [kh,true_and,ite_true,sum_filter]
  · simp only [kh,false_and,ite_false,sum_const_zero]

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_atom_prefix {k l:ℕ} (kp:0<k) (lp:0<l) (p:ℕ) (s:Bool) (x X y Y:ℕ):
    (∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzModularAtom p s k l h j)=
      ∑n∈hurwitzCompactLevels (p^3),hurwitzModularPrimeError p k l n s (max x k) X (max y l) Y:=by
  unfold hurwitzModularAtom
  rw [slice k l x X y Y (fun h j=>∑n∈hurwitzCompactLevels (p^3),hurwitzModularCell p k l n s h j)]
  simp_rw [←cells kp lp]
  rw [sum_comm (s:=hurwitzCompactLevels _)]
  apply sum_congr rfl;intro h _
  rw [sum_comm]

set_option maxHeartbeats 650000 in
private theorem abel_identity (x X y Y:ℕ) (f g:ℕ→ℂ) (c:ℕ→ℕ→ℂ):
    (∑h∈Ioc x X,∑j∈Ioc y Y,f h*g j*c h j)=
      ∑r∈Ioc x X,∑t∈Ioc y Y,hurwitzAbelDifference f X r*hurwitzAbelDifference g Y t*
        (∑h∈Ioc x r,∑j∈Ioc y t,c h j):=by
  let A:=hurwitzAbelDifference f X
  let B:=hurwitzAbelDifference g Y
  have one (h:ℕ) (hh:h∈Ioc x X) (j:ℕ) (hj:j∈Ioc y Y):
      f h*g j*c h j=∑r∈Ioc x X,∑t∈Ioc y Y,A r*B t*(if h≤r ∧ j≤t then c h j else 0):=by
    rw [←recover f hh,←recover g hj,sum_mul,sum_mul]
    apply sum_congr rfl;intro r _
    rw [mul_sum,sum_mul]
    apply sum_congr rfl;intro t _
    change (if h≤r then A r else 0)*(if j≤t then B t else 0)*c h j=_
    by_cases hr:h≤r <;> by_cases jt:j≤t <;> simp [hr,jt]
  calc
    _ = ∑h∈Ioc x X,∑j∈Ioc y Y,∑r∈Ioc x X,∑t∈Ioc y Y,
      A r*B t*(if h≤r ∧ j≤t then c h j else 0):=by
      apply sum_congr rfl;intro h hh;apply sum_congr rfl;exact one h hh
    _ = _ :=by
      rw [←sum_product (f:=fun z:ℕ×ℕ=>∑r∈Ioc x X,∑t∈Ioc y Y,A r*B t*
        (if z.1≤r ∧ z.2≤t then c z.1 z.2 else 0)),sum_comm]
      apply sum_congr rfl;intro r hr
      rw [sum_comm]
      apply sum_congr rfl;intro t ht
      rw [←mul_sum]
      congr 1
      rw [←sum_filter,←sum_product (f:=fun z:ℕ×ℕ=>c z.1 z.2)]
      congr 1
      ext z
      have :=mem_Ioc.mp hr
      have :=mem_Ioc.mp ht
      simp only [mem_filter,mem_product,mem_Ioc]
      omega

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_cell_weight (p:ℕ) {k l:ℕ} (kp:0<k) (lp:0<l) (n:ℤ) (s:Bool)
    (x X y Y:ℕ) (f g:ℕ→ℂ):
    (∑h∈Ioc x X,∑j∈Ioc y Y,f h*g j*(hurwitzModularCell p k l n s h j:ℂ))=
      (∑z∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,f z.1*g z.2)-
      (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k*
        hurwitzWeightedChord k l ((p:ℤ)*n) s x X y Y f g:=by
  let m:ℤ:=(p:ℤ)*n
  let D:ℂ:=(hurwitzDeterminantDensity n.natAbs k l:ℂ)/k
  let L (h j:ℕ):ℝ:=hurwitzDeterminantLength k l m s (h-1:ℕ) h (j-1:ℕ) j
  let F (h j:ℕ):ℂ:=if h.Coprime k ∧ j.Coprime l ∧ hurwitzDeterminantForm k l s h j=m then f h*g j else 0
  have one (h j:ℕ):f h*g j*(hurwitzModularCell p k l n s h j:ℂ)=
      F h j-D*(f h*g j*(L h j:ℂ)):=by
    dsimp only [F,D,L,hurwitzModularCell,m]
    split <;> push_cast <;> ring
  simp_rw [one,sum_sub_distrib,←mul_sum]
  refine congrArg₂ (fun a b:ℂ=>a-b) ?_ ?_
  · rw [←sum_product (f:=fun z:ℕ×ℕ=>F z.1 z.2)]
    unfold F
    rw [←sum_filter]
    refine congrArg (fun S:Finset (ℕ×ℕ)=>∑z∈S,f z.1*g z.2) ?_
    ext z
    simp only [hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,m]
    tauto
  · rw [abel_identity x X y Y f g (fun h j=>(L h j:ℂ))]
    simp only [L,←Complex.ofReal_sum,chord_cells kp lp,m]
    rfl

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_atom_weight (p:ℕ) {k l:ℕ} (kp:0<k) (lp:0<l) (s:Bool)
    (X Y:ℕ) (f g:ℕ→ℂ):
    (∑h∈Ioc 0 X,∑j∈Ioc 0 Y,f h*g j*(hurwitzModularAtom p s k l h j:ℂ))=
      ∑n∈hurwitzCompactLevels (p^3),
      ((∑z∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s k X l Y,f z.1*g z.2)-
      (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k*
        hurwitzWeightedChord k l ((p:ℤ)*n) s k X l Y f g):=by
  let S:=hurwitzCompactLevels (p^3)
  let v (n:ℤ) (h j:ℕ):=f h*g j*(hurwitzModularCell p k l n s h j:ℂ)
  have one (h j:ℕ):f h*g j*(hurwitzModularAtom p s k l h j:ℂ)=
      if k<h ∧ l<j then ∑n∈S,v n h j else 0:=by
    unfold hurwitzModularAtom
    split <;> simp only [Complex.ofReal_sum,mul_sum,S,v,Complex.ofReal_zero,mul_zero]
  simp_rw [one]
  rw [slice k l 0 X 0 Y (fun h j=>∑n∈S,v n h j),max_eq_right k.zero_le,max_eq_right l.zero_le]
  simp_rw [←hurwitz_modular_cell_weight p kp lp]
  rw [sum_comm (s:=hurwitzCompactLevels _)]
  apply sum_congr rfl;intro h _
  rw [sum_comm]

end YoungWu
end

-- FixedShortSmoothChord
section
open MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu
open private domain_meas domain_fin from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
open private radial_product from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzFixedShortRadial (q k : ℝ) (w : Bool) (u : ℝ) :=
  hurwitzNormalizedSignedProfile w (k*u/q)

private theorem ceiling_shift {p k x : ℕ} (pp : 0<p) {u a : ℝ}
    (ax : a≤(k:ℝ)*x/p) (xu : (x:ℝ)<u) :
    a≤(k:ℝ)*u/p ∧ a≤(k:ℝ)*(⌈u⌉₊:ℝ)/p ∧
    |(k:ℝ)*(⌈u⌉₊:ℝ)/p-(k:ℝ)*u/p| ≤ (k:ℝ)/p := by
  have pr := (Nat.cast_pos (α:=ℝ)).mpr pp
  have arg : Monotone (fun z : ℝ=>(k:ℝ)*z/p) :=
    fun v w vw=>div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left vw (Nat.cast_nonneg _)) pr.le
  have au := ax.trans (arg xu.le)
  have uu := Nat.le_ceil u
  refine ⟨au,au.trans (arg uu),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (arg uu)),←sub_div,←mul_sub]
  apply div_le_div_of_nonneg_right _ pr.le
  have gap : (⌈u⌉₊:ℝ)-u≤1 := by linarith [Nat.ceil_lt_add_one ((Nat.cast_nonneg x).trans xu.le)]
  simpa using mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) k)

theorem hurwitz_fixed_short_smooth_chord {a : ℝ} (ap : 0<a) : ∃ B : ℝ,0≤B ∧
    ∀{p k l x X y Y : ℕ},0<p → 0<k → 0<l → a≤(k:ℝ)*x/p → a≤(l:ℝ)*y/p →
    ∀(m : ℤ) (s w z : Bool),
    let f:=hurwitzFixedShortRadial p k w
    let g:=hurwitzFixedShortRadial p l z
    let P:=hurwitzChordPartner k l m s
    let D:=hurwitzChordDomain k l m s x X y Y
    ‖hurwitzWeightedChord k l m s x X y Y (fun i=>f i) (fun j=>conj (g j)) -
      ∫u in D,f u*conj (g (P u))‖ ≤ B*(((k:ℝ)+l)/p)*volume.real D := by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro p k l x X y Y pp kp lp ax ay m s w z f g P D
  rw [hurwitz_weighted_chord_step_integral kp lp]
  let S (u : ℝ) := f (⌈u⌉₊:ℕ)*conj (g (⌈P u⌉₊:ℕ))
  let V (u : ℝ) := f u*conj (g (P u))
  have pm : Measurable P := by
    change Measurable (hurwitzChordPartner (k:ℝ) l m s)
    cases s <;> unfold hurwitzChordPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have fm : Measurable f := (hurwitz_signed_profile_measurable w).comp (by fun_prop : Measurable (fun u : ℝ=>(k:ℝ)*u/p))
  have gm : Measurable g := (hurwitz_signed_profile_measurable z).comp (by fun_prop : Measurable (fun u : ℝ=>(l:ℝ)*u/p))
  have ms : Measurable S := ((measurable_of_countable (fun i : ℕ=>f i)).comp Nat.measurable_ceil).mul
    (Complex.continuous_conj.measurable.comp ((measurable_of_countable (fun j : ℕ=>g j)).comp (Nat.measurable_ceil.comp pm)))
  have mv : Measurable V := fm.mul (Complex.continuous_conj.measurable.comp (gm.comp pm))
  have bounds (u : ℝ) (hu : u∈D) : ‖S u‖≤C^2 ∧ ‖V u‖≤C^2 ∧ ‖S u-V u‖≤C^2*(((k:ℝ)+l)/p) := by
    have fx:=ceiling_shift pp ax hu.1.1
    have gy:=ceiling_shift pp ay (show (y:ℝ)<P u from hu.2.1)
    dsimp only [S,V,f,g,hurwitzFixedShortRadial]
    simp only [norm_mul,Complex.norm_conj,pow_two]
    refine ⟨mul_le_mul ((H w).1 _ fx.2.1) ((H z).1 _ gy.2.1) (norm_nonneg _) c0,
      mul_le_mul ((H w).1 _ fx.1) ((H z).1 _ gy.1) (norm_nonneg _) c0,?_⟩
    have v:=radial_product fx.1 gy.1 fx.2.1 gy.2.1 c0 w z H
    rw [←pow_two,add_div]
    exact v.trans (mul_le_mul_of_nonneg_left (add_le_add fx.2.2 gy.2.2) (sq_nonneg C))
  have fin:=domain_fin (k:ℝ) l m s x X y Y
  have dm:=domain_meas (k:ℝ) l m s x X y Y
  have si : IntegrableOn S D := by
    apply IntegrableOn.of_bound fin ms.aestronglyMeasurable (C^2)
    filter_upwards [ae_restrict_mem dm] with u hu using (bounds u hu).1
  have vi : IntegrableOn V D := by
    apply IntegrableOn.of_bound fin mv.aestronglyMeasurable (C^2)
    filter_upwards [ae_restrict_mem dm] with u hu using (bounds u hu).2.1
  change ‖(∫u in D,S u)-(∫u in D,V u)‖≤_
  rw [←integral_sub si vi]
  exact norm_setIntegral_le_of_norm_le_const fin (fun u hu=>(bounds u hu).2.2)

end YoungWu
end
