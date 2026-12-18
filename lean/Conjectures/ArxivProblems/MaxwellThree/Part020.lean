import Conjectures.ArxivProblems.MaxwellThree.Part019

section

noncomputable section
open Set Filter Topology

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalEquations_det_zero (s h : ℝ) (z : Plane) (c : Triple)
    (hh : h ≠ 0) (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) (nc : c ≠ 0)
    (mass : ∑ i, c i=0) (critical : normalEquations s h c z=0) : detH s h z.1 z.2=0 := by
  have hr i := (radii_pos_of_chamber s h z hh hl i).ne'
  have ann := (normalEquations_zero_iff s h c z mass hl hr).mp critical
  apply (critical_iff s h z.1 z.2 hh hl hr).mp
  let L := fderiv ℝ (chargeMap s h) z
  let d := jacobian s h z.1 z.2
  change d=0
  by_contra hn
  have e1 := ann (1,0)
  have e2 := ann (0,1)
  have k1 : c 1*d=0 := by
    dsimp only [d,jacobian]
    linear_combination (L (0,1)).2*e1-(L (1,0)).2*e2
  have k2 : c 2*d=0 := by
    dsimp only [d,jacobian]
    linear_combination (L (1,0)).1*e2-(L (0,1)).1*e1
  have a := (mul_eq_zero.mp k1).resolve_right hn
  have b := (mul_eq_zero.mp k2).resolve_right hn
  simp only [Fin.sum_univ_three,a,b,add_zero] at mass
  exact nc (by funext i; fin_cases i <;> assumption)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem family_smooth (s h : ℝ → ℝ) (c : ℝ → Triple) (p : ℝ × Plane)
    (hs : ContDiffAt ℝ 1 s p.1) (ht : ContDiffAt ℝ 1 h p.1)
    (hc : ∀ i, ContDiffAt ℝ 1 (fun t => c t i) p.1)
    (hh : h p.1 ≠ 0) (hl : ∀ i, coordinates (s p.1) (h p.1) p.2.1 p.2.2 i ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℝ × Plane => normalEquations (s w.1) (h w.1) (c w.1) w.2) p := by
  have dr i := (radii_pos_of_chamber (s p.1) (h p.1) p.2 hh hl i).ne'
  have S : ContDiffAt ℝ 1 (fun w : ℝ × Plane => s w.1) p := hs.comp p contDiffAt_fst
  have H : ContDiffAt ℝ 1 (fun w : ℝ × Plane => h w.1) p := ht.comp p contDiffAt_fst
  have C i : ContDiffAt ℝ 1 (fun w : ℝ × Plane => c w.1 i) p := (hc i).comp p contDiffAt_fst
  have dL i : ContDiffAt ℝ 1 (fun w : ℝ × Plane => coordinates (s w.1) (h w.1) w.2.1 w.2.2 i) p := by
    fin_cases i <;> dsimp [coordinates] <;> fun_prop (disch := exact hh)
  have dR i : ContDiffAt ℝ 1 (fun w : ℝ × Plane => radii (s w.1) (h w.1) w.2.1 w.2.2 i) p := by
    fin_cases i <;> dsimp [radii] <;> fun_prop
  have vel (u v : ℝ) (i : Fin 3) :
      ContDiffAt ℝ 1 (fun w : ℝ × Plane => logVelocity (s w.1) (h w.1) w.2.1 w.2.2 u v i) p := by
    have B : ContDiffAt ℝ 1 (fun w : ℝ × Plane => coordVelocity (s w.1) (h w.1) u v i) p := by
      fin_cases i <;> dsimp [coordVelocity] <;> fun_prop (disch := exact hh)
    have X : ContDiffAt ℝ 1 (fun w : ℝ × Plane => dx (s w.1) w.2.1 i) p := by
      fin_cases i <;> dsimp [dx] <;> fun_prop
    have Y : ContDiffAt ℝ 1 (fun w : ℝ × Plane => dy (h w.1) w.2.2 i) p := by
      fin_cases i <;> dsimp [dy] <;> fun_prop
    unfold logVelocity
    fun_prop (disch := first | exact hl _ | exact dr _)
  unfold normalEquations
  fun_prop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem path_sheet_compact (s h : ℝ → ℝ) (sign : Triple) (hs : Continuous s) (ht : Continuous h)
    (height : ∀ t ∈ Icc (0:ℝ) 1, h t ≠ 0) (signs : ∀ i, sign i ≠ 0) :
    IsCompact {p : ℝ × Plane | p.1 ∈ Icc (0:ℝ) 1 ∧
      (∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i) ∧
      0 ≤ detH (s p.1) (h p.1) p.2.1 p.2.2} := by
  let I := Icc (0:ℝ) 1
  let shape (t : ℝ) : Plane := (s t,h t)
  let K := shape '' I
  have cs : Continuous shape := hs.prodMk ht
  have cK : IsCompact K := isCompact_Icc.image cs
  have nh : ∀ p ∈ K, p.2 ≠ 0 := by rintro _ ⟨t,ht,rfl⟩; exact height t ht
  let sheet := {w : Plane × Plane | w.1 ∈ K ∧
    (∀ i, 0 < sign i*coordinates w.1.1 w.1.2 w.2.1 w.2.2 i) ∧ 0 ≤ detH w.1.1 w.1.2 w.2.1 w.2.2}
  have comp : IsCompact sheet := Compact.compact_of_det_formula detH detH_eq cK nh sign signs
  let T := {p : ℝ × Plane | p.1 ∈ I ∧ (shape p.1,p.2) ∈ sheet}
  have cp : IsCompact T := by
    let D := (I ×ˢ sheet) ∩ {w : ℝ × (Plane × Plane) | shape w.1=w.2.1}
    have cd : IsCompact D := (isCompact_Icc.prod comp).inter_right
      (isClosed_eq (cs.comp continuous_fst) (continuous_fst.comp continuous_snd))
    have eq : (fun w : ℝ × (Plane × Plane) => (w.1,w.2.2)) '' D=T := by
      ext p
      constructor
      · rintro ⟨⟨t,a,z⟩,⟨⟨hi,hk⟩,he⟩,rfl⟩
        exact ⟨hi,he.symm ▸ hk⟩
      · intro hp
        exact ⟨(p.1,shape p.1,p.2),⟨⟨hp.1,hp.2⟩,rfl⟩,rfl⟩
    rw [← eq]
    exact cd.image (by fun_prop)

  have eq : T={p : ℝ × Plane | p.1 ∈ I ∧
      (∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i) ∧
      0 ≤ detH (s p.1) (h p.1) p.2.1 p.2.2} := by
    ext p
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨p.1,h.1,rfl⟩,h.2⟩⟩
  exact eq ▸ cp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem path_chamber_open (s h : ℝ → ℝ) (sign : Triple) (hs : Continuous s) (ht : Continuous h) :
    IsOpen {p : ℝ × Plane | h p.1 ≠ 0 ∧
      ∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i} := by
  let U := {p : ℝ × Plane | h p.1 ≠ 0 ∧
    ∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨hh,hp⟩ := hp
    have sh : ContinuousAt (fun w : ℝ × Plane => s w.1) p := (hs.comp continuous_fst).continuousAt
    have ht' : ContinuousAt (fun w : ℝ × Plane => h w.1) p := (ht.comp continuous_fst).continuousAt
    have ev (i : Fin 3) : ∀ᶠ w : ℝ × Plane in 𝓝 p,
        0 < sign i*coordinates (s w.1) (h w.1) w.2.1 w.2.2 i := by
      have H : ContinuousAt (fun w : ℝ × Plane => sign i*coordinates (s w.1) (h w.1) w.2.1 w.2.2 i) p := by
        apply continuousAt_const.mul
        have X : ContinuousAt (fun w : ℝ × Plane => w.2.1) p := (continuous_fst.comp continuous_snd).continuousAt
        have Y : ContinuousAt (fun w : ℝ × Plane => w.2.2) p := (continuous_snd.comp continuous_snd).continuousAt
        fin_cases i
        · exact (continuousAt_const.sub X).add (((sh.sub continuousAt_const).mul Y).div ht' hh)
        · exact X.sub ((sh.mul Y).div ht' hh)
        · exact Y.div ht' hh
      exact continuousAt_const.eventually_lt H (hp i)
    exact (ht'.eventually_ne hh).and (Filter.eventually_all.mpr ev)
  exact op

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normal_path_count (s h : ℝ → ℝ) (c : ℝ → Triple) (sign : Triple)
    (hs : ContDiff ℝ 1 s) (ht : ContDiff ℝ 1 h) (hc : ∀ i, ContDiff ℝ 1 (fun t => c t i))
    (height : ∀ t ∈ Icc (0:ℝ) 1, h t ≠ 0) (signs : ∀ i, sign i ≠ 0)
    (nc : ∀ t ∈ Icc (0:ℝ) 1, c t ≠ 0) (mass : ∀ t, ∑ i, c t i=0) :
    let fiber (t : ℝ) := {z : Plane | (∀ i, 0 < sign i*coordinates (s t) (h t) z.1 z.2 i) ∧
      normalEquations (s t) (h t) (c t) z=0}
    (fiber 0).encard = (fiber 1).encard := by
  let I := Icc (0:ℝ) 1
  let U := {p : ℝ × Plane | h p.1 ≠ 0 ∧
    ∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i}
  have op : IsOpen U := path_chamber_open s h sign hs.continuous ht.continuous
  let G (p : ℝ × Plane) := normalEquations (s p.1) (h p.1) (c p.1) p.2
  have sm (p : ℝ × Plane) (hp : p ∈ U) : ContDiffAt ℝ 1 G p :=
    family_smooth s h c p hs.contDiffAt ht.contDiffAt (fun i => (hc i).contDiffAt) hp.1
      (fun i => right_ne_zero_of_mul (hp.2 i).ne')
  let T := {p : ℝ × Plane | p.1 ∈ I ∧
    (∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i) ∧
    0 ≤ detH (s p.1) (h p.1) p.2.1 p.2.2}
  have cp : IsCompact T := path_sheet_compact s h sign hs.continuous ht.continuous height signs
  have sub {p : ℝ × Plane} (hp : p ∈ T) : p ∈ U := ⟨height p.1 hp.1,hp.2.1⟩
  have compact : IsCompact {p : ℝ × Plane | p.1 ∈ I ∧ p ∈ U ∧ G p=0} := by
    let := isCompact_iff_compactSpace.mp cp
    have cont : Continuous (fun p : T => G p.1) := continuous_iff_continuousAt.mpr
      (fun p => (sm p.1 (sub p.2)).continuousAt.comp continuous_subtype_val.continuousAt)
    have closed := isClosed_eq cont (g := fun _ => (0:Plane)) continuous_const
    have eq : Subtype.val '' {p : T | G p.1=0} = {p : ℝ × Plane | p.1 ∈ I ∧ p ∈ U ∧ G p=0} := by
      ext p
      constructor
      · rintro ⟨⟨q,hq⟩,hz,rfl⟩; exact ⟨hq.1,sub hq,hz⟩
      · rintro ⟨hi,hu,hg⟩
        have hz := normalEquations_det_zero (s p.1) (h p.1) p.2 (c p.1) hu.1
          (fun i => right_ne_zero_of_mul (hu.2 i).ne') (nc _ hi) (mass _) hg
        exact ⟨⟨p,hi,hu.2,hz.ge⟩,hg,rfl⟩
    rw [← eq]; exact closed.isCompact.image continuous_subtype_val
  have count := Transport.open_path_count U op G compact sm (by
    intro p hu hi hg
    exact normalEquations_regular (s p.1) (h p.1) p.2 (c p.1) hu.1 (fun i => right_ne_zero_of_mul (hu.2 i).ne')
      (nc _ hi) (mass _) hg)
  simpa [U,G,height 0 (by simp),height 1 (by simp)] using count

end MaxwellCausticExtremum.Chart

end
end
