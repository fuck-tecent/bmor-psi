import Conjectures.Tfc.Tf047.LevelRadius
import Conjectures.Tfc.Tf047.Normalize
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

open MeasureTheory TfcTf000 TfcTf000.AlphaZero Set Filter Topology
namespace TF47
noncomputable section
variable {N : ℕ}

def rho (u : ℕ → Profile N) (f : ℕ → ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  let A := ∫ x, |u j x|^2
  let B := ∫ x, |u j x|^4
  let c := (A/B)^((1:ℝ)/2)
  let ℓ := (c^2*A)^(1/(N : ℝ))
  (c*f j (ℓ*r))^((4:ℝ)/3)

private lemma strictProfile {a : Parameters} {v : Profile a.N}
    (hv : IsGroundState a v) (f : ℝ → ℝ) (ha : AntitoneOn f (Ici 0))
    (hp : ∀ r, 0 ≤ r → 0 < f r) (hr : ∀ x, v x = f ‖x‖)
    (he : ∀ x, potential a v x = v x^(2-a.p)+v x^(a.q-a.p)) :
    StrictAntiOn f (Ici 0) := by
  let : Nonempty (Fin a.N) := ⟨⟨0,hv.isAdmissible.N_pos⟩⟩
  obtain ⟨b,hb⟩ := exists_norm_eq (Space a.N) (show (0:ℝ) ≤ 1 by norm_num)
  let w : RadialBoundary.WeakRadialWitness v :=
    ⟨f,ha.mono Ioi_subset_Ici_self,fun r h => (hp r h.le).le,.of_forall hr⟩
  intro r h t ht hrt
  have hl := P2Mass.ground_potential_strictAntiOn_general hv w hb h ht hrt
  refine lt_of_le_of_ne (ha h ht hrt.le) ?_
  intro eq
  change potential a v (t • b) < potential a v (r • b) at hl
  rw [he,he,hr,hr,norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ t from ht),
    Real.norm_of_nonneg (show 0 ≤ r from h),hb,mul_one,mul_one,eq] at hl
  exact lt_irrefl _ hl

private lemma scale (s : Family N (4/3) 4) (hq : ∀ i,s.q i = 4)
    (u v : ℕ → Profile N) (f : ℕ → ℝ → ℝ) (i : ℕ)
    (ht : TranslationEquivalent (u i) (v i))
    (hv : IsGroundState (s.par i) (v i)) (hr : ∀ x, v i x = f i ‖x‖)
    (hp : ∀ r, 0 ≤ r → 0 < f i r) (hstrict : StrictAntiOn (f i) (Ici 0)) :
    (∀ x : Space N, rho u f i ‖x‖ = absPow (4/3) (normalizedProfile (s.par i) (v i)) x) ∧
    StrictAntiOn (rho u f i) (Ici 0) := by
  obtain ⟨z,hz⟩ := ht
  have ha := (massL2_congr_ae hz).trans (massL2_translate z (v i))
  have hb : (∫ x, |u i x|^4) = localLq (s.par i).q (v i) := by
    have hq' : (s.par i).q = 4 := hq i
    rw [hq',← localLq_translate z 4 (v i),← localLq_congr_ae hz 4]
    simp only [localLq,lebesgue,absPow,show (4:ℝ) = ((4:ℕ):ℝ) from by norm_num,Real.rpow_natCast]
  let c := normalizingAmplitude (s.par i) (v i)
  let ℓ := normalizingRadius (s.par i) (v i)
  have hc : 0 < c := normalizingAmplitude_pos hv.isAdmissible hv.isSolution.1 hv.isSolution.2.2.1
  have hl : 0 < ℓ := normalizingRadius_pos hv.isAdmissible hv.isSolution.1 hv.isSolution.2.2.1
  have hz' (r : ℝ) : rho u f i r = (c*f i (ℓ*r))^((4:ℝ)/3) := by
    have hk : ((s.par i).q - 2)⁻¹ = (1:ℝ)/2 := by rw [show (s.par i).q = 4 from hq i]; norm_num
    unfold rho
    dsimp only
    rw [hb,show (∫ x, |u i x|^2) = massL2 (v i) from ha,one_div,one_div]
    dsimp only [ℓ,c,normalizingRadius,normalizingAmplitude]
    rw [hk,one_div]
    rfl
  constructor
  · intro x
    unfold absPow
    have he : normalizedProfile (s.par i) (v i) x = c * v i (ℓ • x) := normalizedProfile_apply _ _ _
    rw [hz',he,hr,norm_smul,Real.norm_of_nonneg hl.le,
       abs_of_pos (mul_pos hc (hp _ (mul_nonneg hl.le (norm_nonneg _))))]
  · intro r h t ht hrt
    rw [hz',hz']
    exact Real.rpow_lt_rpow (mul_pos hc (hp _ (mul_nonneg hl.le ht))).le
      (mul_lt_mul_of_pos_left (hstrict (mul_nonneg hl.le h) (mul_nonneg hl.le ht)
        (mul_lt_mul_of_pos_left hrt hl)) hc) (by norm_num)

set_option maxHeartbeats 600000 in
theorem level (s : Family N (4/3) 4) (hq : ∀ i,s.q i = 4) (u : ℕ → Profile N)
    (hu : ∀ i, IsGroundState (s.par i) (u i)) :
    ∃ (C : ℕ → ℝ) (a : State s C) (z : ℕ → Space N) (f : ℕ → ℝ → ℝ) (R : ℕ → ℝ),
      (∀ j, AntitoneOn (f j) (Ici 0) ∧ ContinuousOn (f j) (Ici 0) ∧
        ∀ᵐ x ∂volume, u j (x+z j) = f j ‖x‖) ∧
      (∀ j (x : Space N), rho u f j ‖x‖ = a.ρ j x) ∧
      (∀ᶠ j in atTop, 0 < R j ∧ ∀ r : ℝ, 0 ≤ r → (rho u f j r = 1/4 ↔ r = R j)) ∧
      Tendsto R atTop (𝓝 (unitRadius N)) := by
  choose v f htr hgr hc hf hanti hfp hrad hpos heq _hint using fun i =>
    midCenter (N:=N) (α:=s.α i) (p:=4/3) (q:=s.q i) (hu i) s.hp'
  have ho i (x y : Space N) (hxy : ‖x‖ ≤ ‖y‖) : v i y ≤ v i x := by
    rw [hrad,hrad]
    exact hanti i (norm_nonneg _) (norm_nonneg _) hxy
  have h i := normFacts (a:=s.par i) (hgr i) (hpos i) (hc i) (ho i)
  have e i := normLaw (a:=s.par i) (hgr i) (hpos i) (heq i)
  let C := fun i => interaction (s.par i) (normalizedProfile (s.par i) (v i))
  let a : State s C :=
    ⟨v,hgr,fun i => absPow (4/3) (normalizedProfile (s.par i) (v i)),fun _ => rfl,fun _ => rfl,
      fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2.1,
      fun i => (h i).2.2.2.2.1, fun i => (h i).2.2.2.2.2,
      fun i x => (e i x).1,fun i x => (e i x).2⟩
  have sc i := scale s hq u v f i (htr i) (hgr i) (hrad i) (hfp i)
    (strictProfile (a:=s.par i) (hgr i) (f i) (hanti i) (hfp i) (hrad i) (heq i))
  obtain ⟨R,hR,ht⟩ := levelRadius a (rho u f) (fun i => (sc i).1) (fun i => (sc i).2)
  choose z hz using show ∀ i, ∃ z, u i =ᵐ[lebesgue N] TfcTf000.translate z (v i) from htr
  refine ⟨C,a,z,f,R,fun i => ⟨hanti i,(hf i).continuousOn,?_⟩,fun i => (sc i).1,hR,ht⟩
  have he : TfcTf000.translate (-(z i)) (u i) =ᵐ[lebesgue N] v i := by
    simpa only [translate_neg_translate] using translate_ae_eq (-(z i)) (hz i)
  filter_upwards [he] with x hx
  change u i (x - -(z i)) = v i x at hx
  rw [sub_neg_eq_add] at hx
  exact hx.trans (hrad i x)

end
end TF47
