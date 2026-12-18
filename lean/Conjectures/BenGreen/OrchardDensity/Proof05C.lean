import Conjectures.BenGreen.OrchardDensity.Proof05B

noncomputable section
section
section SourceSweepOrbit
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem through_orbit (Z : B.Routing) {i : B.Incident} {p : B.Node}
    (h : B.incident (B.carrier i) p) : ∃ k, Z.point i k = p := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨k,hk⟩ := Z.same_orbit (j := (p,r)) (i := i) hr.symm
  exact ⟨k,congrArg Prod.fst hk⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem through_subset (Z : B.Routing) {i : B.Incident}
    (hR : 0 < w.R) (hi : i.1 ∈ w.nodes B K) (J : ℕ) :
    w.through J (B.carrier i) ⊆ (segment (stepBound L K J * w.R)).image (Z.point i) := by
  intro p hp
  obtain ⟨hp',h⟩ := mem_through.mp hp
  obtain ⟨k,rfl⟩ := through_orbit Z h
  exact mem_image.mpr ⟨k,travel_box Z hR hi hp',rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem through_card (Z : B.Routing) (l : B.Carrier) (hR : 0 < w.R) (J : ℕ) :
    (w.through J l).card ≤ (2*stepBound L J J+1)*w.R := by
  rcases (w.through J l).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  obtain ⟨hp',r,rfl⟩ := mem_through.mp hp
  apply (card_le_card (through_subset Z (i := (p,r)) hR hp' J)).trans
  apply card_image_le.trans
  rw [segment_card,add_mul,one_mul,mul_assoc]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem orbit_sum (Z : B.Routing) {i : B.Incident} {N : ℕ}
    (hR : 0 < w.R) (hi : i.1 ∈ w.nodes B K)
    (hn : stepBound L K J ≤ N) (f : B.Node → ℝ)
    (hs : ∀ p, p ∉ w.nodes B J → f p = 0) :
    ∑ p ∈ w.through J (B.carrier i), f p = ∑ k ∈ segment (N*w.R), f (Z.point i k) := by
  have hi' : Function.Injective (Z.point i) := Z.site_injective i
  rw [← sum_image hi'.injOn]
  apply sum_subset
  · apply (through_subset Z hR hi J).trans
    apply image_mono
    intro k hk
    exact inside.mpr ((inside.mp hk).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hn)))
  intro p hp hn
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  exact hs _ (fun h => hn (mem_through.mpr ⟨h,i.2,Z.point_label i k⟩))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepOrbit
section SourceSweepRay
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slope_error (h : B.Good D) (Z : B.Routing)
    {i : B.Incident} {k : ℤ} {j : ℕ} (hb : ¬ B.bad G j i.1.val) (hk : G.start j ≤ k.natAbs) :
    ‖Z.slopeAt i k - B.velocity D (B.carrier i)‖ ≤ dyad j := by
  have ha := B.accurate G h Z (i := i) hb hk
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases hn : 0 ≤ k
  · have he : (k.natAbs:ℤ) = k := by omega
    simpa only [he,Prod.fst_sub,Prod.snd_sub,velocity] using max_le ha.xp ha.yp
  have he : -(k.natAbs:ℤ) = k := by omega
  simpa only [he,Prod.fst_sub,Prod.snd_sub,velocity] using max_le ha.xm ha.ym
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem motion_error (h : B.Good D) (Z : B.Routing)
    {i : B.Incident} {k : ℤ} {j : ℕ} (hb : ¬ B.bad G j i.1.val) (hk : G.start j ≤ k.natAbs) :
    ‖B.u (Z.point i k) - B.u i.1 - (k:ℝ) • B.velocity D (B.carrier i)‖ ≤
      |(k:ℝ)| * dyad j := by
  by_cases hn : k = 0
  · simp [hn,Z.point_zero]
  have he : (k:ℝ) • Z.slopeAt i k = B.u (Z.point i k) - B.u i.1 := by
    ext <;> simp only [Routing.slopeAt, Routing.atStep, Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp
  rw [← he, ← smul_sub, norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (slope_error h Z hb hk) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem index_error (h : B.Good D) (Z : B.Routing)
    {i : B.Incident} {k : ℤ} {j : ℕ} (hb : ¬ B.bad G j i.1.val) (hk : G.start j ≤ k.natAbs) :
    ‖indexReal ((Z.point i k).val - i.1.val) -
        (k:ℝ) • ((mesh L a)⁻¹ • B.velocity D (B.carrier i))‖ ≤
      4 + (mesh L a)⁻¹ * (|(k:ℝ)| * dyad j) := by
  let p := Z.point i k
  have hh (q : B.Node) : ‖B.cellPoint q - indexReal q‖ ≤ 2 :=
    (norm_le_l1 _).trans (B.cell_error q)
  let c := (k:ℝ) • ((mesh L a)⁻¹ • B.velocity D (B.carrier i))
  have hd : ‖B.cellPoint p - B.cellPoint i.1 - c‖ ≤
      (mesh L a)⁻¹ * (|(k:ℝ)| * dyad j) := by
    unfold c cellPoint
    rw [smul_comm (k:ℝ), ← smul_sub, ← smul_sub, norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mesh_pos S))]
    exact mul_le_mul_of_nonneg_left (motion_error h Z hb hk) (inv_nonneg.mpr (mesh_pos S).le)
  rw [indexReal_sub]
  have hs : indexReal p - indexReal i.1 - c =
      ((B.cellPoint i.1 - indexReal i.1) - (B.cellPoint p - indexReal p)) +
      (B.cellPoint p - B.cellPoint i.1 - c) := by abel
  change ‖indexReal p-indexReal i.1-c‖ ≤ _
  rw [hs]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans ((add_le_add (hh _) (hh _)).trans_eq (by norm_num))) hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ray (w : View) (P : B.Physical D) (i : B.Incident) (t : ℝ) :=
  w.site P i.1 + t • P.tangent (B.carrier i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem progress_error (P : B.Physical D) (Z : B.Routing)
    {i : B.Incident} {k : ℤ} {N : ℕ} (hb : ¬ B.bad G w.j i.1.val)
    (hk : G.start w.j ≤ k.natAbs) (hn : k ∈ segment (N*w.R)) (hR : 0 < w.R) :
    ‖w.pos P (Z.point i k) - w.pos P i.1 - ((k:ℝ)/w.R) • P.tangent (B.carrier i)‖ ≤
      ‖P.A.toContinuousLinearMap‖ * (4/(w.R:ℝ)+(mesh L a)⁻¹*(N*dyad w.j)) := by
  have hr : 0 < (w.R:ℝ) := by exact_mod_cast hR
  let c := (mesh L a)⁻¹ • B.velocity D (B.carrier i)
  let z := indexReal ((Z.point i k).val - i.1.val) - (k:ℝ) • c
  have he : w.pos P (Z.point i k) - w.pos P i.1 - ((k:ℝ)/w.R) • P.tangent (B.carrier i)
      = P.A ((w.R:ℝ)⁻¹ • z) := by
    unfold z View.pos Physical.scaledRank Physical.tangent c
    rw [← smul_sub,← map_sub,← indexReal_sub,sub_sub_sub_cancel_right,
      map_smul P.A (w.R:ℝ)⁻¹,map_sub,map_smul P.A (k:ℝ),smul_sub,smul_smul,div_eq_inv_mul]
  rw [he]
  apply (P.A.toContinuousLinearMap.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,div_le_iff₀ hr]
  apply (index_error P.good Z hb hk).trans
  have hb' := inside.mp hn
  rw [Nat.cast_mul] at hb'
  rw [add_mul,div_mul_cancel₀ _ hr.ne',mul_assoc, mul_right_comm (N:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb' (dyad_pos _).le) (inv_nonneg.mpr (mesh_pos S).le))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRay
section SourceSweepUniform
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Anchor (w : View) (G : Schedule D.tests) (K : ℕ) {B : Rooted S} (b : B.Incident) : Prop :=
  B.live D (B.carrier b) ∧ b.1 ∈ w.nodes B K ∧ ¬ B.bad G w.j b.1.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem anchor_iff {l : B.Carrier} :
    l ∈ w.active G B K ↔ ∃ b : B.Incident, B.carrier b = l ∧ Anchor w G K b := by
  rw [mem_active]
  constructor
  · rintro ⟨hl,b,rfl,hb,hb'⟩
    exact ⟨b,rfl,hl,hb,hb'⟩
  rintro ⟨b,rfl,hl,hb,hb'⟩
  exact ⟨hl,b,rfl,hb,hb'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_coord (hg : P.Geometry) (w : View) (b : B.Incident) (t : ℝ) :
    ray w P b t =
    ((w.site P b.1).1 + t * P.speed (B.carrier b),
    B.slope (B.carrier b) * ((w.site P b.1).1 + t * P.speed (B.carrier b)) +
    w.off P (B.carrier b)) := by
  have he := w.site_incident P (B.incident_at b.1 b.2)
  change (w.site P b.1).2 = B.slope (B.carrier b) * (w.site P b.1).1 + w.off P (B.carrier b) at he
  rw [ray,hg.motion]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,he]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reach (A : Frame) (K : ℕ) : ℝ := ‖A.toContinuousLinearMap‖ * K + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reach_pos (A : Frame) (K : ℕ) : 0 < reach A K := by unfold reach; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fst_le (p : Pt) : |p.1| ≤ ‖p‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact le_max_left _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem snd_le (p : Pt) : |p.2| ≤ ‖p‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_max_right _ _
namespace Survey
variable (s : Survey P G F Y)
include s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pos : ∀ᶠ i in F, 0 < (Y i).R := s.large.eventually (eventually_gt_atTop 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inv : Tendsto (fun i => ((Y i).R:ℝ)⁻¹) F (𝓝 0) := inv_nat.comp s.large
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale : ∀ᶠ i in F, 0 < P.scale (Y i).q (Y i).R :=
  (s.accurate 1 1 zero_lt_one).mono fun _ h => h.positive
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem close (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, ∀ p ∈ (Y i).nodes B K, dist ((Y i).site P p) ((Y i).pos P p) ≤ ε := by
  filter_upwards [s.accurate K ε he] with i hi
  intro p hp
  rw [dist_eq_norm]
  exact (norm_le_l1 _).trans (hi.site p (.inl (mem_nodes.mp hp)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded (K : ℕ) :
    ∀ᶠ i in F, ∀ p ∈ (Y i).nodes B K, ‖(Y i).site P p‖ ≤ reach P.A K := by
  filter_upwards [s.close K zero_lt_one,s.pos] with i hi hr
  intro p hp
  have ht := norm_sub_norm_le ((Y i).site P p) ((Y i).pos P p)
  rw [← dist_eq_norm] at ht
  have hu : ‖(Y i).pos P p‖ ≤ ‖P.A.toContinuousLinearMap‖ * K := rank_bound hr (mem_nodes.mp hp)
  unfold reach
  linarith only [ht,hi p hp,hu]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_bound (K : ℕ) :
    ∀ᶠ i in F, ∀ l ∈ (Y i).active G B K,
       |(Y i).off P l| ≤ (1+L) * reach P.A K := by
  filter_upwards [s.bounded K] with i hi
  intro l hl
  obtain ⟨b,rfl,hb⟩ := anchor_iff.mp hl
  have hk := hi _ hb.2.1
  have he := (Y i).site_incident P (B.incident_at b.1 b.2)
  change _ = B.slope (B.carrier b) * _ + (Y i).off P (B.carrier b) at he
  rw [← sub_eq_iff_eq_add'.mpr he,add_mul,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ((snd_le _).trans hk)
    (mul_le_mul (B.slope_bound _) ((fst_le _).trans hk) (abs_nonneg _) (S.patch 0).L_pos.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem progress (Z : B.Routing) (K N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, ∀ b : B.Incident, Anchor (Y i) G K b →
      ∀ k ∈ segment (N*(Y i).R), G.start (Y i).j ≤ Int.natAbs k →
      dist ((Y i).pos P (Z.point b k)) (ray (Y i) P b (k/(Y i).R)) ≤ ε := by
  have hh := ((s.inv.const_mul 4).add (((dyad_zero.comp s.late).const_mul (N:ℝ)).const_mul
    (mesh L a)⁻¹)).const_mul ‖P.A.toContinuousLinearMap‖
  simp only [mul_zero,add_zero] at hh
  filter_upwards [s.pos,s.close K (half_pos he),hh.eventually (gt_mem_nhds (half_pos he))]
    with i hr hc h
  intro b hb k hk hk'
  have hu := progress_error P Z hb.2.2 hk' hk hr
  have hv := hc _ hb.2.1
  rw [dist_comm,dist_eq_norm] at hv
  rw [dist_eq_norm,ray,← sub_sub]
  rw [div_eq_mul_inv (4:ℝ)] at hu
  have hu' := hu.trans (le_of_lt h)
  let a := (Y i).pos P (Z.point b k)
  let b₁ := (Y i).pos P b.1
  let b₂ := (Y i).site P b.1
  let z := ((k:ℝ)/(Y i).R) • P.tangent (B.carrier b)
  change ‖a-b₂-z‖ ≤ ε
  rw [show a-b₂-z = a-b₁-z+(b₁-b₂) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hu' hv).trans_eq (add_halves ε))
end Survey
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepUniform
section SourceSweepRayIntegral
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def along (f : Pt → ℝ) (m h : ℝ) : ℝ := ∫ x : ℝ, f (x,m*x+h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_integral (hg : P.Geometry) (f : Pt → ℝ) (w : View) (b : B.Incident) :
    P.speed (B.carrier b) * (∫ t, f (ray w P b t)) =
      along f (B.slope (B.carrier b)) (w.off P (B.carrier b)) := by
  let l := B.carrier b
  let g := fun x => f (x, B.slope l * x + w.off P l)
  have he (t : ℝ) : f (ray w P b t) = g ((w.site P b.1).1 + t * P.speed l) := by
    rw [ray_coord hg]
  simp only [he]
  have hi := Measure.integral_comp_mul_right (fun x => g ((w.site P b.1).1 + x)) (P.speed l)
  rw [integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr (hg.speed_pos l))] at hi
  rw [hi]
  exact mul_inv_cancel_left₀ (hg.speed_pos l).ne' _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_support (s : Survey P G F Y) (K J : ℕ) {M : ℝ} {f : Pt → ℝ} (hf : Off f M) :
    ∃ N : ℕ, stepBound L K J ≤ N ∧
      ∀ᶠ i in F, ∀ b : B.Incident, Anchor (Y i) G K b → Off (f ∘ ray (Y i) P b) N := by
  obtain ⟨c,hc,hl⟩ := s.geo.lower
  obtain ⟨N,hN⟩ := exists_nat_gt ((M + reach P.A K)/c)
  refine ⟨max N (stepBound L K J),le_max_right _ _,?_⟩
  filter_upwards [s.bounded K] with i hi
  intro b hb t ht
  apply hf
  have ha := (fst_le _).trans (hi _ hb.2.1)
  have hn : (N:ℝ) ≤ |t| :=
    (Nat.cast_le.mpr (le_max_left _ _)).trans ht
  have hu : M + reach P.A K ≤ |t * P.speed (B.carrier b)| := by
    rw [abs_mul,abs_of_pos (s.geo.speed_pos _)]
    exact ((div_lt_iff₀ hc).mp hN).le.trans
      (mul_le_mul hn (hl _) hc.le (abs_nonneg _))
  apply le_trans _ (fst_le _)
  rw [ray_coord s.geo]
  simp only
  have he := abs_sub (((Y i).site P b.1).1 + t * P.speed (B.carrier b))
    ((Y i).site P b.1).1
  rw [add_sub_cancel_left] at he
  linarith only [hu,he,ha]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tangent_bound (h : P.Geometry) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, B.live D l → P.speed l ≤ C ∧ ‖P.tangent l‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := h.upper
  have hL := (S.patch 0).one_le
  refine ⟨L*C,mul_pos (S.patch 0).L_pos hC,fun l hl => ?_⟩
  have hh := (hc l hl).trans (le_mul_of_one_le_left hC.le hL)
  refine ⟨hh,?_⟩
  rw [h.motion,Prod.norm_def]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (h.speed_pos l)]
  exact max_le hh (mul_le_mul (B.slope_bound _) (hc l hl)
    (h.speed_pos _).le (S.patch 0).L_pos.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_quadrature (s : Survey P G F Y) (K N : ℕ) {M : ℝ} {f : Pt → ℝ}
    (hc : Continuous f) (hf : Off f M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, ∀ b : B.Incident, Anchor (Y i) G K b →
      Off (f ∘ ray (Y i) P b) N →
      |(∑ k ∈ segment (N*(Y i).R), f (ray (Y i) P b (k/(Y i).R))) / (Y i).R -
       (∫ t, f (ray (Y i) P b t))| ≤ (2*N+1:ℝ)*ε := by
  obtain ⟨C,_,hC⟩ := tangent_bound s.geo
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuous_iff.mp
    (hf.compact.uniformContinuous_of_continuous hc) ε he
  have h := s.inv.mul_const C
  rw [zero_mul] at h
  filter_upwards [s.pos,h.eventually (gt_mem_nhds hη)] with i hi hr
  intro b hb hs
  have hcont : Continuous (f ∘ ray (Y i) P b) := hc.comp (by unfold ray; fun_prop)
  refine quadrature N _ hi _ hcont (fun t ht => hs t ht) he.le ?_
  intro x y hxy
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hh
  rw [ray,ray,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul hxy (hC _ hb.1).2 (norm_nonneg _) (by positivity)).trans_lt hr
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRayIntegral
section SourceSweepSample
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exceptional_sum {N R t : ℕ} (hR : 0 < R) {ε C : ℝ} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (f g : ℤ → ℝ) (hf : ∀ k, |f k| ≤ C) (hg : ∀ k, |g k| ≤ C)
    (h : ∀ k ∈ segment (N*R), t ≤ Int.natAbs k → |f k - g k| ≤ ε) :
    |(∑ k ∈ segment (N*R), f k) / R - (∑ k ∈ segment (N*R), g k) / R| ≤
      (2*N+1:ℝ)*ε + ((2*t+1:ℝ)/R)*(2*C) := by
  let S := segment (N*R)
  let T := S.filter fun k => k.natAbs < t
  have ht : T ⊆ segment t := by
    intro k hk
    have hh := (mem_filter.mp hk).2
    rw [segment,mem_Icc]
    omega
  have hu : (T.card:ℝ) ≤ 2*t+1 := by exact_mod_cast (card_le_card ht).trans_eq (segment_card _)
  have hs : (S.card:ℝ) ≤ (2*N+1:ℝ) * R := by
    rw [show S = _ from rfl,segment_card]
    push_cast
    linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)),← sum_sub_distrib,
    div_le_iff₀ (by positivity : 0 < (R:ℝ))]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ k ∈ S, (ε + if k.natAbs < t then 2*C else 0)) ?_ ?_
  · apply sum_le_sum
    intro k hk
    split_ifs with hkt
    · exact (abs_sub _ _).trans (by linarith [hf k,hg k])
    · rw [add_zero]
      exact h k hk (le_of_not_gt hkt)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hs he)
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*C))).trans_eq (by field_simp)
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ViewSample (w : View) (P : B.Physical D) (J : ℕ) (f : Pt → ℝ)
    (l : B.Carrier) : ℝ :=
  P.speed l * ((∑ p ∈ w.through J l, f (w.pos P p)) / w.R)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pos_off {M : ℝ} {f : Pt → ℝ} (hf : Off f M)
    (hj : aperture P.A M ≤ J) (hR : 0 < w.R) (p : B.Node) (hp : p ∉ w.nodes B J) :
    f (w.pos P p) = 0 := by
  apply hf
  by_contra! h
  exact hp (mem_nodes.mpr (box_mono (Nat.mul_le_mul_right _ hj) (scaledRank_le hR h.le)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.early_error (s : Survey P G F Y) :
    Tendsto (fun i => (2 * (G.start (Y i).j:ℝ)+1) / (Y i).R) F (𝓝 0) := by
  have h := (s.early.const_mul 2).add s.inv
  simp only [mul_zero,add_zero] at h
  exact h.congr fun i => by rw [add_div,one_div,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.integrate (s : Survey P G F Y) (Z : B.Routing) (K : ℕ)
    {M : ℝ} {f : Pt → ℝ} (hc : Continuous f) (hf : Off f M)
    (hj : aperture P.A M ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ l ∈ (Y i).active G B K,
       |ViewSample (Y i) P J f l - along f (B.slope l) ((Y i).off P l)| ≤ ε := by
  obtain ⟨C,hC,hc'⟩ := s.geo.upper
  obtain ⟨N,hN,hs⟩ := ray_support s K J hf
  obtain ⟨B₀,hB,hf'⟩ := hf.bound hc
  let W := (2*N+1:ℝ)
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨e,he,hsmall⟩ := small_mul hε (C * (W+2*B₀+W))
  obtain ⟨η,hη,hd⟩ := Metric.uniformContinuous_iff.mp
    (hf.compact.uniformContinuous_of_continuous hc) e he
  filter_upwards [s.pos, s.early_error.eventually (gt_mem_nhds he), hs,
    s.progress Z K N (half_pos hη),ray_quadrature s K N hc hf he] with i hr ht hs' hp hu
  intro l hl
  obtain ⟨b,rfl,hb⟩ := anchor_iff.mp hl
  have hv := hu b hb (hs' b hb)
  let z (k : ℤ) := (Y i).pos P (Z.point b k)
  let a (k : ℤ) := ray (Y i) P b (k/(Y i).R)
  have hh : ∀ k ∈ segment (N*(Y i).R), G.start (Y i).j ≤ Int.natAbs k →
      |f (z k)-f (a k)| ≤ e := by
    intro k hk hk'
    rw [← Real.dist_eq]
    exact (hd ((hp b hb k hk hk').trans_lt (half_lt_self hη))).le
  have hx := exceptional_sum hr he.le hB.le (fun k => f (z k)) (fun k => f (a k))
    (fun _ => hf' _) (fun _ => hf' _) hh
  have hd' := hx.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_of_lt ht) (by positivity : 0 ≤ 2*B₀)))
  rw [ViewSample,← ray_integral s.geo f (Y i) b,← mul_sub,abs_mul,abs_of_pos (s.geo.speed_pos _),
    orbit_sum Z hr hb.2.1 hN _ (pos_off hf hj hr)]
  refine le_trans (mul_le_mul (hc' _ hb.1) ((abs_sub_le _ _ _).trans (add_le_add hd' hv))
    (abs_nonneg _) hC.le) ?_
  exact le_trans (le_of_eq (by unfold W at *; ring)) hsmall.le
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepSample
end
section
section SourceSweepFlags
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def roleSet (B : Rooted S) (I : Finset B.Carrier) (r : Fin 3) : Finset B.Carrier :=
  I.filter fun l => B.role l = r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_roleSet {I : Finset B.Carrier} {l : B.Carrier} {r : Fin 3} :
    l ∈ roleSet B I r ↔ l ∈ I ∧ B.role l = r := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem role_sum (I : Finset B.Carrier) (f : B.Carrier → ℝ) :
    (∑ l ∈ I, f l) = ∑ r : Fin 3, ∑ l ∈ roleSet B I r, f l := by
  simp only [roleSet,sum_filter]
  rw [sum_comm (s := univ)]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_through (w : View) (J : ℕ) (I : Finset B.Carrier) (r : Fin 3)
    (f : B.Carrier → B.Node → ℝ) :
    ∑ l ∈ roleSet B I r, ∑ p ∈ w.through J l, f l p =
    ∑ p ∈ w.nodes B J, if B.atRole p r ∈ I then f (B.atRole p r) p else 0 := by
  simp only [View.through,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have he (l) (hl : l ∈ roleSet B I r) : B.incident l p ↔ B.atRole p r = l := by
    obtain ⟨_,rfl⟩ := mem_roleSet.mp hl
    exact ⟨B.incident_role,fun h => ⟨_,h⟩⟩
  refine Eq.trans (sum_congr rfl (fun l hl => if_congr (he _ hl) rfl rfl)) ?_
  simp only [sum_ite_eq,mem_roleSet,B.role_at,and_true]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem total_through (w : View) (J : ℕ) (I : Finset B.Carrier) :
    ∑ l ∈ I, ((w.through J l).card:ℝ) ≤ 4 * ((w.nodes B J).card:ℝ) := by
  rw [role_sum]
  have hh (r : Fin 3) :
      ∑ l ∈ roleSet B I r, ((w.through J l).card:ℝ) ≤ (w.nodes B J).card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (show (∑ l ∈ roleSet B I r, ∑ _p ∈ w.through J l, (1:ℝ)) ≤
        ∑ _p ∈ w.nodes B J, (1:ℝ) by
          rw [sum_through w J I r (fun _ _ => (1:ℝ))]
          exact sum_le_sum fun p _ => by split <;> norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ 4 by norm_num) (Nat.cast_nonneg _))
  simpa using sum_le_sum (s := univ) (fun r _ => hh r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.many (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ J : ℕ, ∀ᶠ i in F, ∀ l ∈ (Y i).active G B K,
       (Y i).R ≤ ((Y i).through J l).card := by
  obtain ⟨C,hC,hc⟩ := tangent_bound s.geo
  let M := 1 + (reach P.A K + 2*C)
  refine ⟨aperture P.A M,?_⟩
  filter_upwards [s.pos,s.bounded K,s.progress Z K 2 zero_lt_one,
    s.early.eventually (gt_mem_nhds zero_lt_one)] with i hi hb hp ht
  intro l hl
  obtain ⟨b,rfl,hb'⟩ := anchor_iff.mp hl
  let R := (Y i).R
  have hr : 0 < (R:ℝ) := by exact_mod_cast hi
  have hstart : G.start (Y i).j < R := by
    exact_mod_cast (div_lt_one hr).mp ht
  rw [← card_range (Y i).R]
  apply card_le_card_of_injOn (fun k : ℕ => Z.point b ((R+k:ℕ):ℤ))
  · intro k hk
    have hk' : k < R := mem_range.mp hk
    have hn : ((R+k:ℕ):ℤ) ∈ segment (2*R) := by rw [segment,mem_Icc];omega
    have he := hp b hb' _ hn (by omega)
    rw [Int.cast_natCast,dist_eq_norm] at he
    refine mem_through.mpr ⟨mem_nodes.mpr (scaledRank_le hi ?_),b.2,Z.point_label _ _⟩
    let x := (Y i).pos P (Z.point b ((R+k:ℕ):ℤ))
    let y := ray (Y i) P b ((R+k:ℕ) / (R:ℝ))
    have hu : ‖y‖ ≤ reach P.A K + 2*C := by
      have ha : ((R+k:ℕ):ℝ) / R ≤ 2 := (div_le_iff₀ hr).mpr (by exact_mod_cast (by omega : R+k ≤ 2*R))
      refine (norm_add_le _ _).trans (add_le_add (hb _ hb'.2.1) ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((R+k:ℕ):ℝ)/R)]
      exact mul_le_mul ha (hc _ hb'.1).2 (norm_nonneg _) (by norm_num)
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le x y)).trans (add_le_add he hu)
  · intro a _ c _ he
    have hz : ((R+a:ℕ):ℤ) = ((R+c:ℕ):ℤ) := Z.site_injective b he
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.count (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F,
        (((Y i).active G B K).card : ℝ) ≤ C * (Y i).R := by
  obtain ⟨J,hj⟩ := s.many Z K
  refine ⟨4 * cap J,mul_pos (by norm_num) (cap_pos J),?_⟩
  filter_upwards [hj,s.pos] with i hi hr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((Y i).R:ℝ))
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun l hl => Nat.cast_le.mpr (hi l hl))).trans ?_
  apply (total_through (Y i) J _).trans
  exact (mul_le_mul_of_nonneg_left (nodes_card_le _ B J hr) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlags
section SourceSweepIntensity
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def spatialMean (u : Index → ℝ) :=
  limUnder atTop fun n : ℕ => rectangle u true true n n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mean_value {u : Index → ℝ} {c : ℝ} (h : RectMean u c) :
    spatialMean u = c := by
  apply Tendsto.limUnder_eq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := h true true ε hε
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq]
  exact hm _ hn _ hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaleFeature (f : Feature d → ℝ) (t : Feature d) : ℝ :=
  max 0 t.2.2 * f t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_scaleFeature {f : Feature d → ℝ} (hf : Continuous f) :
    Continuous (scaleFeature f) := by unfold scaleFeature; fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale_feature (hg : P.Geometry) (v : B.Decoration d) (f : Feature d → ℝ)
    (l : B.Carrier) :
    scaleFeature f (P.feature v l) = P.speed l * f (P.feature v l) := by
  unfold scaleFeature Physical.feature
  rw [max_eq_right (hg.speed_pos l).le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def intensity (P : B.Physical D) (v : B.Decoration d) (r : Fin 3)
    (f : Feature d → ℝ) : ℝ :=
  jac P.A * spatialMean (P.liveField v r (scaleFeature f))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem intensity_pos (hg : P.Geometry) (hv : P.Generic v)
    {r : Fin 3} {f : Feature d → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {l : B.Carrier} (hr : B.role l = r) (hl : B.live D l) (hp : 0 < f (P.feature v l)) :
    0 < intensity P v r f := by
  obtain ⟨c,hc,h⟩ := hv.flags r _ (continuous_scaleFeature hf)
  rw [intensity, mean_value hc.1]
  apply mul_pos (jac_pos _)
  apply h (fun t => mul_nonneg (le_max_left _ _) (hn t)) l hr hl
  rw [scale_feature hg]
  exact mul_pos (hg.speed_pos _) hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem feature_bound (hg : P.Geometry) (hv : P.Generic v) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, B.live D l → ‖P.feature v l‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := hv.bounded
  obtain ⟨M,hM,hm⟩ := hg.upper
  let R := max C (max L M)
  refine ⟨R,hC.trans_le (le_max_left _ _),fun l hl => ?_⟩
  have hr : 0 ≤ R := (hC.trans_le (le_max_left _ _)).le
  have hw : ‖v l‖ ≤ R := (pi_norm_le_iff_of_nonneg hr).mpr
    fun j => (hc l j).trans (le_max_left _ _)
  unfold Physical.feature
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact max_le hw (le_trans (max_le_max (B.slope_bound _) ((abs_of_pos (hg.speed_pos l)).trans_le
    (hm l hl))) (le_max_right _ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem attr_bound (hg : P.Geometry) (hv : P.Generic v)
    {f : Feature d → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, B.live D l → |f (P.feature v l)| ≤ C := by
  obtain ⟨c,_,hc⟩ := feature_bound hg hv
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Feature d) c).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),fun l hl => ?_⟩
  exact (hM _ (by rw [Metric.mem_closedBall,dist_zero_right];exact hc l hl)).trans (le_max_right _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem liveField_bound (hg : P.Geometry) (hv : P.Generic v)
    {f : Feature d → ℝ} (hf : Continuous f) (r : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, |P.liveField v r f p| ≤ C := by
  obtain ⟨M,hM,hm⟩ := attr_bound hg hv hf
  refine ⟨M,hM,fun p => ?_⟩
  unfold Physical.liveField cells
  split
  · dsimp only
    split
    · exact hm _ (by assumption)
    · exact (abs_zero).trans_le hM.le
  · exact (abs_zero).trans_le hM.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem liveField_value (hg : P.Geometry) (v : B.Decoration d) (r : Fin 3)
    (f : Feature d → ℝ) (p : B.Node) :
    P.liveField v r (scaleFeature f) p.val =
    if B.live D (B.atRole p r) then P.speed (B.atRole p r) * f (P.feature v (B.atRole p r))
    else 0 := by
  rw [Physical.liveField,cells_node,scale_feature hg]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.live_limit (s : Survey P G F Y) (hv : P.Generic v)
    (r : Fin 3) {f : Feature d → ℝ} (hf : Continuous f)
    {M : ℝ} {ψ : Pt → ℝ} (hψ : Continuous ψ) (hs : Off ψ M)
    (hk : aperture P.A M ≤ K) :
    Tendsto (fun i => amount (Y i).q (Y i).R K fun p =>
      P.liveField v r (scaleFeature f) p * ψ (P.scaledRank (Y i).q (Y i).R p))
      F (𝓝 (intensity P v r f * ∫ x, ψ x)) := by
  obtain ⟨C,_,hb⟩ := liveField_bound s.geo hv (continuous_scaleFeature hf) r
  obtain ⟨c,hc,_⟩ := hv.flags r _ (continuous_scaleFeature hf)
  rw [intensity, mean_value hc.1]
  exact s.scales.physical_limit P hb hc hψ hs hk
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepIntensity
section SourceSweepEmpirical
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lines (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) (r : Fin 3) :=
  roleSet B (w.active G B K) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_lines {r : Fin 3} {l : B.Carrier} :
    l ∈ lines w G B K r ↔ l ∈ w.active G B K ∧ B.role l = r := mem_roleSet
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagged (w : View) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (K : ℕ) (r : Fin 3) (f : Feature d → ℝ) (ψ : Pt → ℝ)
    (p : Index) : ℝ :=
  B.cells (fun b =>
    if B.atRole b r ∈ w.active G B K then
      P.speed (B.atRole b r) * f (P.feature v (B.atRole b r)) * ψ (w.pos P b)
    else 0) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagged_sum (w : View) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (K : ℕ) (r : Fin 3) (f : Feature d → ℝ) (ψ : Pt → ℝ) :
    (∑ l ∈ lines w G B K r, f (P.feature v l) * ViewSample w P K ψ l) / w.R =
    amount w.q w.R K (flagged w G P v K r f ψ) := by
  let W := fun (l : B.Carrier) (p : B.Node) => P.speed l * f (P.feature v l) * ψ (w.pos P p)
  unfold amount flagged
  rw [← nodes_sum,← sum_through w K _ r W]
  unfold lines W ViewSample
  simp only [← mul_sum, sq (w.R:ℝ), div_mul_eq_div_div, sum_div]
  exact sum_congr rfl fun _ _ => by rw [← sum_div]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagged_control (hg : P.Geometry) (w : View) (G : Schedule D.tests)
    (v : B.Decoration d) (K : ℕ) (r : Fin 3) (f : Feature d → ℝ) (ψ : Pt → ℝ)
    {C M : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (hu : ∀ p, |P.liveField v r (scaleFeature f) p| ≤ C)
    (hψ : ∀ x, |ψ x| ≤ M) (p : Index) (hp : p ∈ box w.q (K*w.R)) :
    |flagged w G P v K r f ψ p - P.liveField v r (scaleFeature f) p *
       ψ (P.scaledRank w.q w.R p)| ≤ (C*M)*gate (B.bad G w.j p) := by
  by_cases hh : S.active (S.atIndex B.root p)
  · let b : B.Node := ⟨p,hh⟩
    change |flagged w G P v K r f ψ b.val - P.liveField _ _ _ b.val * ψ (w.pos P b)| ≤ _
    rw [flagged,cells_node]
    by_cases h : B.atRole b r ∈ w.active G B K
    · rw [if_pos h,liveField_value hg,if_pos (mem_active.mp h).1,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg hc hm) (gate_nonneg _)
    rw [if_neg h,zero_sub,abs_neg]
    by_cases hb : B.bad G w.j p
    · rw [gate_of hb,mul_one,abs_mul]
      exact mul_le_mul (hu _) (hψ _) (abs_nonneg _) hc
    have hn : ¬ B.live D (B.atRole b r) := fun h' =>
      h (mem_active.mpr ⟨h',(b,r),rfl,mem_nodes.mpr hp,hb⟩)
    rw [liveField_value hg,if_neg hn,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg hc hm) (gate_nonneg _)
  simp only [flagged,Physical.liveField,cells,dif_neg hh,zero_mul,sub_zero,abs_zero]
  exact mul_nonneg (mul_nonneg hc hm) (gate_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.sample_limit (s : Survey P G F Y) (hv : P.Generic v)
    (r : Fin 3) {f : Feature d → ℝ} (hf : Continuous f)
    {M : ℝ} {ψ : Pt → ℝ} (hψ : Continuous ψ) (hs : Off ψ M)
    (hk : aperture P.A M ≤ K) :
    Tendsto (fun i => (∑ l ∈ lines (Y i) G B K r, f (P.feature v l) *
      ViewSample (Y i) P K ψ l) / (Y i).R)
      F (𝓝 (intensity P v r f * ∫ x, ψ x)) := by
  obtain ⟨C,hC,hc⟩ := liveField_bound s.geo hv (continuous_scaleFeature hf) r
  obtain ⟨B₀,hB,hb⟩ := hs.bound hψ
  refine close_limit (s.live_limit hv r hf hψ hs hk) (C*B₀) fun ε he => ?_
  filter_upwards [(s.small K).eventually (gt_mem_nhds he)] with i hi
  rw [flagged_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_lt hi) (mul_pos hC hB).le)
  unfold amount
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg ((Y i).R:ℝ)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (flagged_control s.geo (Y i) G v K r f ψ hC.le hB.le hc hb))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.lines_count (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, ∀ r, ((lines (Y i) G B K r).card:ℝ) ≤ C * (Y i).R := by
  obtain ⟨C,hC,hc⟩ := s.count Z K
  exact ⟨C,hC,hc.mono fun _ hi r =>
    (Nat.cast_le.mpr (card_filter_le _ (fun l => B.role l = r))).trans hi⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.line_limit (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (r : Fin 3) {f : Feature d → ℝ} (hf : Continuous f)
    {M : ℝ} {ψ : Pt → ℝ} (hψ : Continuous ψ) (hs : Off ψ M)
    (hk : aperture P.A M ≤ K) :
    Tendsto (fun i => (∑ l ∈ lines (Y i) G B K r, f (P.feature v l) *
      along ψ (B.slope l) ((Y i).off P l)) / (Y i).R)
      F (𝓝 (intensity P v r f * ∫ x, ψ x)) := by
  obtain ⟨C,hC,hc⟩ := s.lines_count Z K
  obtain ⟨B₀,hB,hb⟩ := attr_bound s.geo hv hf
  refine close_limit (s.sample_limit hv r hf hψ hs hk) (C*B₀) fun ε he => ?_
  filter_upwards [s.integrate Z K hψ hs hk he,hc,s.pos] with i hi hci hr
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < ((Y i).R:ℝ)),div_le_iff₀
    (by positivity : 0 < ((Y i).R:ℝ))]
  refine (sum_error _ _ _ (B₀*ε) ?_).trans ?_
  · intro l hl
    have h := (mem_lines.mp hl).1
    rw [← mul_sub,abs_mul,abs_sub_comm]
    exact mul_le_mul (hb _ (mem_active.mp h).1) (hi _ h) (abs_nonneg _) hB.le
  exact (mul_le_mul_of_nonneg_right (hci r) (mul_pos hB he).le).trans_eq (by ring)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepEmpirical
section SourceSweepIntervals
open Filter Topology MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def prof (A : ℕ → Prop) (n : ℕ) := ((range n).filter A).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prof_eq (A : ℕ → Prop) (n : ℕ) :
    (prof A n:ℝ) = (𝔼 k ∈ range n, gate (A k)) * n := by
  rw [expect_eq_sum_div_card,gate_sum,card_range]
  by_cases hn : n = 0
  · simp [hn,prof]
  rw [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prof_error {A : ℕ → Prop} {p ε : ℝ} {a b : ℕ}
    (ha : |(𝔼 k ∈ range a, gate (A k)) - p| ≤ ε)
    (hb : |(𝔼 k ∈ range b, gate (A k)) - p| ≤ ε) :
    p * ((b:ℝ)-a) - ε*((b:ℝ)+a) ≤ ((Ico a b).filter A).card := by
  have hh : ((prof A b:ℝ) - prof A a) ≤ ((Ico a b).filter A).card := by
    rw [sub_le_iff_le_add]
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro k hk
    simp only [mem_union,mem_filter,mem_Ico,mem_range] at hk ⊢
    by_cases h : a ≤ k
    · exact .inl ⟨⟨h,hk.1⟩,hk.2⟩
    exact .inr ⟨lt_of_not_ge h,hk.2⟩
  apply le_trans _ hh
  rw [prof_eq,prof_eq]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (Nat.cast_nonneg (α := ℝ) b)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem positive_interval {T R N : ℕ} {u t p c e : ℝ} (hR : 0 < R)
    (ht : 0 < t) (hT : (T:ℝ) ≤ t/4*R) (hn : 8 ≤ t*R)
    (hc : 0 < c) (hp : c ≤ p) (he : 0 ≤ e) (hsmall : e * (2*N) ≤ c*t/16)
    (hu : 0 ≤ u) (hN : u+t ≤ N) (A : ℕ → Prop)
    (h : ∀ k ≥ T, |(𝔼 j ∈ range k, gate (A j)) - p| ≤ e) :
    ∃ V : Finset ℕ, c*t/8*R ≤ V.card ∧
      ∀ k ∈ V, T ≤ k ∧ u * R ≤ k ∧ (k:ℝ)+1 ≤ (u+t)*R ∧ A k := by
  let a := ⌈(u+t/4)*R⌉₊
  let b := ⌈(u+3*t/4)*R⌉₊
  have ha : (u+t/4)*R ≤ a := Nat.le_ceil _
  have hb : (u+3*t/4)*R ≤ b := Nat.le_ceil _
  have ha' : (a:ℝ) < (u+t/4)*R+1 := Nat.ceil_lt_add_one (by positivity)
  have hb' : (b:ℝ) < (u+3*t/4)*R+1 := Nat.ceil_lt_add_one (by positivity)
  have ha'' : T ≤ a := Nat.cast_le (α := ℝ) |>.mp
    (by linarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) R)])
  have hab : (b:ℝ)-a ≥ t/4*R := by linarith
  have hab' : a ≤ b := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  refine ⟨(Ico a b).filter A, ?_, ?_⟩
  · have hh : (b:ℝ)+a ≤ 2*N*R := by
      linarith [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) R)]
    apply le_trans _ (prof_error (h a ha'') (h b (ha''.trans hab')))
    have hh' : c * (t/4*R) ≤ p*((b:ℝ)-a) := mul_le_mul hp hab (by positivity) (hc.trans_le hp).le
    linarith only [hh',mul_le_mul_of_nonneg_left hh he,
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) R),
      mul_nonneg hc.le (show 0 ≤ t*R by positivity)]
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  obtain ⟨ha₁,hb₁⟩ := mem_Ico.mp hk
  exact ⟨ha''.trans ha₁,by linarith [Nat.cast_le (α := ℝ) |>.mpr ha₁],
    by linarith [show (k:ℝ)+1 ≤ b by exact_mod_cast hb₁],hk'⟩
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sideIndex (u : ℝ) (n : ℕ) : ℤ := if 0 ≤ u then n else -(n:ℤ)-1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem side_inj (u : ℝ) : Function.Injective (sideIndex u) := by
  intro i j h
  unfold sideIndex at h
  split_ifs at h <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem side_shift {u t : ℝ} {k T N R : ℕ} (hR : 0 < R)
    (hN : |u|+t ≤ N) (hk : T ≤ k) (ha : |u| * R ≤ k) (hb : (k:ℝ)+1 ≤ (|u|+t)*R) :
    sideIndex u k ∈ segment (N*R) ∧ T ≤ (sideIndex u k).natAbs ∧
    |(sideIndex u k:ℝ)/R-u| ≤ t := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hh : k+1 ≤ N*R := by exact_mod_cast hb.trans (mul_le_mul_of_nonneg_right hN hr.le)
  unfold sideIndex
  rw [segment,mem_Icc,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hr,div_le_iff₀ hr]
  split_ifs with h
  · rw [abs_of_nonneg h] at ha hb
    refine ⟨by omega,by omega,?_⟩
    push_cast
    constructor <;> linarith
  rw [abs_of_neg (lt_of_not_ge h)] at ha hb
  refine ⟨by omega,by omega,?_⟩
  push_cast
  constructor <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem steps_interval (h : B.Good D) (Z : B.Routing) {i : B.Incident}
    (hi : Anchor w G K i) {N : ℕ} {u t : ℝ}
    (hr : 0 < w.R) (ht : 0 < t) (hu : |u|+t ≤ N) (hn : 8 ≤ t*w.R)
    (hT : (G.start w.j:ℝ) ≤ t/4*w.R)
    (hs : dyad w.j * (2*N) ≤ Patches.threshold L δ*t/16) :
    ∃ V : Finset ℤ, Patches.threshold L δ*t/8*w.R ≤ V.card ∧
      ∀ k ∈ V, k ∈ segment (N*w.R) ∧ G.start w.j ≤ Int.natAbs k ∧
        |(k:ℝ)/w.R-u| ≤ t ∧ B.chosen D (Z.point i k) := by
  let A (n : ℕ) := B.chosen D (Z.point i (sideIndex u n))
  have he (k : ℕ) (hk : G.start w.j ≤ k) :
      |(𝔼 j ∈ range k, gate (A j)) - B.rate D (B.carrier i)| ≤ dyad w.j := by
    have hh := B.accurate G h Z (i := i) hi.2.2 hk
    by_cases h : 0 ≤ u
    · simpa only [A,sideIndex,if_pos h,Routing.countPlus] using hh.cp
    simpa only [A,sideIndex,if_neg h,Routing.countMinus] using hh.cm
  have hp : Patches.threshold L δ ≤ B.rate D (B.carrier i) := by
    refine le_trans ?_ (h.live_rate hi.1)
    exact le_mul_of_one_le_right S.threshold_pos.le
      (by linarith only [abs_nonneg (B.wx D (B.carrier i)),abs_nonneg (B.wy D (B.carrier i))])
  obtain ⟨W,hw,hm⟩ := positive_interval hr ht hT hn S.threshold_pos hp (dyad_pos w.j).le
    hs (abs_nonneg u) hu A he
  refine ⟨W.image (sideIndex u),by rwa [card_image_of_injective _ (side_inj u)],?_⟩
  intro k hk
  obtain ⟨n,h,rfl⟩ := mem_image.mp hk
  obtain ⟨hk,ha,hb,hc⟩ := hm n h
  obtain ⟨hd,hf,hg⟩ := side_shift hr hu hk ha hb
  exact ⟨hd,hf,hg,hc⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.steps (s : Survey P G F Y) (Z : B.Routing) (K N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in F, ∀ b : B.Incident, Anchor (Y i) G K b → ∀ u : ℝ, |u|+t ≤ N →
      ∃ V : Finset ℤ, Patches.threshold L δ*t/8*(Y i).R ≤ V.card ∧
      ∀ k ∈ V, k ∈ segment (N*(Y i).R) ∧ G.start (Y i).j ≤ Int.natAbs k ∧
        |(k:ℝ)/(Y i).R-u| ≤ t ∧ B.chosen D (Z.point b k) := by
  have hh := (dyad_zero.comp s.late).mul_const (2*N:ℝ)
  rw [zero_mul] at hh
  have he := S.threshold_pos
  filter_upwards [s.pos,(tendsto_natCast_atTop_atTop.comp s.large).eventually
    (eventually_ge_atTop (8/t)),s.early.eventually (gt_mem_nhds (by positivity : 0 < t/4)),
    hh.eventually (gt_mem_nhds (by positivity : 0 < Patches.threshold L δ*t/16))]
    with i hr hn hT hs
  intro b hb u hu
  exact steps_interval P.good Z hb hr ht hu ((div_le_iff₀' ht).mp hn)
    ((div_le_iff₀ (by positivity : 0 < ((Y i).R:ℝ))).mp (le_of_lt hT)) (le_of_lt hs)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepIntervals
section SourceSweepSelected
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_size (w : View) (P : B.Physical D) (b : B.Incident)
    {C M D₀ : ℝ} (hb : ‖w.site P b.1‖ ≤ M) (hc : ‖P.tangent (B.carrier b)‖ ≤ C)
    (_hC : 0 ≤ C) {t : ℝ} (ht : |t| ≤ D₀) :
    ‖ray w P b t‖ ≤ M + D₀*C := by
  refine (norm_add_le _ _).trans (add_le_add hb ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ht hc (norm_nonneg _) ((abs_nonneg _).trans ht)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_locate (w : View) (P : B.Physical D) (b : B.Incident) (Z : B.Routing)
    {C M : ℝ} {N : ℕ} (hR : 0 < w.R)
    (hb : ‖w.site P b.1‖ ≤ M) (hc : ‖P.tangent (B.carrier b)‖ ≤ C)
    (hC : 0 ≤ C) {k : ℤ} (hk : k ∈ segment (N*w.R))
    (ha : dist (w.pos P (Z.point b k)) (ray w P b (k/w.R)) ≤ 1) :
    Z.point b k ∈ w.nodes B (aperture P.A (1+(M+N*C))) := by
  have ht : |(k:ℝ)/w.R| ≤ N := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (w.R:ℝ)), div_le_iff₀ (by positivity : 0 < (w.R:ℝ)),
      ← Nat.cast_mul]
    exact inside.mp hk
  rw [dist_eq_norm] at ha
  exact mem_nodes.mpr (scaledRank_le hR ((sub_le_iff_le_add.mp
    (norm_sub_norm_le _ _)).trans (add_le_add ha (ray_size _ _ _ hb hc hC ht))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ray_at (hg : P.Geometry) (w : View) (b : B.Incident) (x : ℝ)
    {t r C : ℝ} (hh : |r-(x-(w.site P b.1).1)/P.speed (B.carrier b)| ≤ t)
    (hC : P.speed (B.carrier b) ≤ C) :
    |(ray w P b r).1 - x| ≤ t*C := by
  have hp := hg.speed_pos (B.carrier b)
  rw [ray_coord hg]
  simp only
  rw [show (w.site P b.1).1 + r * P.speed (B.carrier b) - x =
    (r - (x-(w.site P b.1).1)/P.speed (B.carrier b)) * P.speed (B.carrier b) by
      rw [sub_mul,div_mul_cancel₀ _ hp.ne']; ring]
  rw [abs_mul,abs_of_pos hp]
  exact mul_le_mul hh hC hp.le ((abs_nonneg _).trans hh)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.selected (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ᶠ i in F,
      ∀ l ∈ (Y i).active G B K, ∀ x : ℝ, |x| ≤ 5 →
        ∃ V : Finset B.Node, c*t*(Y i).R ≤ V.card ∧
          ∀ p ∈ V, B.chosen D p ∧ B.incident l p ∧ |((Y i).site P p).1 - x| ≤ t := by
  obtain ⟨C,hC,hc⟩ := tangent_bound s.geo
  obtain ⟨m,hm,h₀⟩ := s.geo.lower
  let M := reach P.A K
  have hM : 0 < M := reach_pos _ _
  obtain ⟨N,hN⟩ := exists_nat_gt ((5+M)/m + 1)
  let J := aperture P.A (1+(M+N*C))
  have hθ := S.threshold_pos
  refine ⟨Patches.threshold L δ / (4*(C+1))/8,by positivity,?_⟩
  intro t ht ht'
  let r := t/(4*(C+1))
  have hr : 0 < r := by unfold r; positivity
  have hh : r * (4*(C+1)) = t := div_mul_cancel₀ _ (by positivity)
  have hc' : r*C ≤ t/4 := by linarith
  have hr' : r ≤ 1 := by linarith [mul_pos hr hC]
  have h₁ : 0 < t/4 := by positivity
  filter_upwards [s.pos,s.bounded K,s.close J h₁,s.progress Z K N h₁,s.steps Z K N hr]
    with i hR hb hq hp hs
  intro l hl x hx
  obtain ⟨b,rfl,ha⟩ := anchor_iff.mp hl
  let u := (x-((Y i).site P b.1).1)/P.speed (B.carrier b)
  have hu : |u|+r ≤ N := by
    apply le_trans _ hN.le
    apply add_le_add _ hr'
    unfold u
    rw [abs_div,abs_of_pos (s.geo.speed_pos _)]
    exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hx
      ((fst_le _).trans (hb _ ha.2.1)))) hm (h₀ _)
  obtain ⟨V,hcard,hV⟩ := hs b ha u hu
  have hz : Function.Injective (Z.point b) := Z.site_injective b
  refine ⟨V.image (Z.point b), ?_,?_⟩
  · rw [card_image_of_injective _ hz]
    exact le_trans (le_of_eq (by unfold r;ring)) hcard
  intro p h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  obtain ⟨hk₁,hk₂,hk₃,hk₄⟩ := hV k hk
  refine ⟨hk₄,⟨b.2,Z.point_label b k⟩,?_⟩
  have hkp := hp b ha k hk₁ hk₂
  have hkj := step_locate (Y i) P b Z hR (hb _ ha.2.1) (hc _ ha.1).2 hC.le hk₁
    (hkp.trans (by linarith))
  have he := hq _ hkj
  have hf := ray_at s.geo (Y i) b x hk₃ (hc _ ha.1).1
  let z := ray (Y i) P b (k/(Y i).R)
  have hdist : dist ((Y i).site P (Z.point b k)) z ≤ t/4+t/4 :=
    (dist_triangle _ _ _).trans (add_le_add he hkp)
  rw [dist_eq_norm] at hdist
  exact (abs_sub_le _ z.1 _).trans ((add_le_add ((fst_le _).trans hdist)
    (hf.trans hc')).trans (by linarith))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepSelected
section SourceSweepAnnulus
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_choice {B c C : ℝ} (hb : 0 < B) (hc : 0 < c) (hC : 0 < C) :
    ∃ (t : ℝ) (N : ℕ), 0 < t ∧ t ≤ 1/2 ∧ 0 < N ∧ C < N * (c*t) ∧
      2 * (B*t^2) < 1/N := by
  let D := 2*B + 2
  have hd : 2 < D := by unfold D;linarith
  have hD : 0 < D := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (C*D/c)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 0 < k by exact_mod_cast hk')
  let t := 1/(D*k)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,k^2,ht,?_,by exact_mod_cast (sq_pos_of_pos hk'),?_,?_⟩
  · unfold t
    gcongr
    exact hd.le.trans (le_mul_of_one_le_right hD.le hk₁)
  · apply lt_of_mul_lt_mul_right _ hD.le
    have hh := (div_lt_iff₀ hc).mp hk
    exact hh.trans_eq (by unfold t;push_cast;field_simp)
  · have hh : 2*B < D^2 := by unfold D; nlinarith [sq_nonneg B]
    unfold t
    push_cast
    field_simp
    exact hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def annRadius (N k : ℕ) := 1 + (k:ℝ) / N
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ann_bounds {N k : ℕ} (hk : k ∈ range N) :
    1 ≤ annRadius N k ∧ annRadius N k ≤ 2 := by
  rw [mem_range] at hk
  have hn : 0 < N := by omega
  have h : (k:ℝ)/N < 1 := (div_lt_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hk)
  exact ⟨le_add_of_nonneg_right (by positivity),by unfold annRadius;linarith⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ann_gap {N : ℕ} (_hN : 0 < N) {r : ℝ} (hr : 2*r < 1/N)
    (x : ℝ) {k j : ℕ} (hk : |x - annRadius N k| ≤ r)
    (hj : |x - annRadius N j| ≤ r) : j ≤ k := by
  by_contra! h
  have hd : (k:ℝ)+1 ≤ j := by exact_mod_cast h
  have he := div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) N)
  rw [add_div] at he
  unfold annRadius at hk hj
  linarith [(abs_le.mp hk).2,(abs_le.mp hj).1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ann_count {α : Type*} (I : Finset α) (m : α → ℝ)
    {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 2*r < 1/N) :
    ∑ k ∈ range N, (I.filter fun l => |m l - annRadius N k| ≤ r).card ≤ I.card := by
  let W := fun k => I.filter fun l => |m l - annRadius N k| ≤ r
  have hh : (↑(range N) : Set ℕ).PairwiseDisjoint W := by
    intro k _ j _ hne
    refine disjoint_left.mpr fun l hl hj => hne ?_
    have a := (mem_filter.mp hl).2
    have b := (mem_filter.mp hj).2
    exact le_antisymm (ann_gap hN hr (m l) b a) (ann_gap hN hr (m l) a b)
  rw [← card_biUnion hh]
  apply card_le_card
  intro l hl
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
  exact (mem_filter.mp hj).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem annulus {α : Type*} (I : ℕ → Finset α) (m : ℕ → α → ℝ)
    {B c C : ℝ} (hb : 0 < B) (hc : 0 < c) (hC : 0 < C)
    (hi : ∀ᶠ R in U, ((I R).card:ℝ) ≤ C * R) :
    ∃ t ρ : ℝ, 0 < t ∧ t ≤ 1/2 ∧ 0 < B*t^2 ∧ B*t^2 ≤ 1 ∧ 0 < ρ ∧
      1 ≤ ρ^2 ∧ ρ^2 ≤ 2 ∧ ∀ᶠ R in U,
      (((I R).filter fun l => |m R l - ρ^2| ≤ B*t^2).card:ℝ) ≤ c*t*R := by
  obtain ⟨t,N,ht,ht',hn,hc',hr⟩ := gap_choice hb hc hC
  have hk : ∃ k ∈ range N, ∀ᶠ R in U,
      (((I R).filter fun l => |m R l - annRadius N k| ≤ B*t^2).card:ℝ) ≤ c*t*R := by
    by_contra! he
    have hall : ∀ᶠ R in U, ∀ k ∈ range N,
        ¬ (((I R).filter fun l => |m R l - annRadius N k| ≤ B*t^2).card:ℝ) ≤ c*t*R :=
      (eventually_all_finite (range N).finite_toSet).mpr fun k hk =>
        (he k hk).mono fun _ h => not_le.mpr h
    obtain ⟨R,hR,hr',hh⟩ := (hi.and (((eventually_gt_atTop 0).filter_mono U_le).and hall)).exists
    have hsum : (∑ k ∈ range N, c*t*(R:ℝ)) ≤
        ∑ k ∈ range N, (((I R).filter fun l => |m R l - annRadius N k| ≤ B*t^2).card:ℝ) :=
      sum_le_sum fun k hk => (lt_of_not_ge (hh k hk)).le
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc] at hsum
    rw [← Nat.cast_sum] at hsum
    have hcnt := Nat.cast_le (α := ℝ) |>.mpr (ann_count (I R) (m R) hn hr)
    exact (mul_lt_mul_of_pos_right hc' (by positivity : 0 < (R:ℝ))).not_ge
      (hsum.trans (hcnt.trans hR))
  obtain ⟨k,hk,hw⟩ := hk
  obtain ⟨h₁,h₂⟩ := ann_bounds hk
  have ha : 0 < annRadius N k := zero_lt_one.trans_le h₁
  have hu : 1/(N:ℝ) ≤ 1 := (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hn)
  refine ⟨t,√(annRadius N k),ht,ht',by positivity,by linarith,Real.sqrt_pos.mpr ha,?_⟩
  rw [Real.sq_sqrt ha.le]
  exact ⟨h₁,h₂,hw⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepAnnulus
section SourceSweepDisk
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def len2 (z : Pt) : ℝ := z.1^2 + z.2^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def radius2 (m h : ℝ) : ℝ := h^2/(1+m^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nearest (m h : ℝ) : ℝ := -(m*h)/(1+m^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def margin (L t : ℝ) : ℝ := 16*(1+L^2)*t^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem norm_sq_le (z : Pt) : ‖z‖^2 ≤ len2 z := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,len2]
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_len {z : Pt} {m h : ℝ} (he : z.2 = m*z.1+h) :
    len2 z = radius2 m h + (1+m^2) * (z.1 - nearest m h)^2 := by
  have hp : 0 < 1+m^2 := by positivity
  unfold len2 radius2 nearest
  rw [he]
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem radius2_le {z : Pt} {m h : ℝ} (he : z.2 = m*z.1+h) :
    radius2 m h ≤ len2 z := by
  rw [line_len he]
  exact le_add_of_nonneg_right (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearest_bound {m h : ℝ} (hr : radius2 m h ≤ 2) : |nearest m h| ≤ 2 := by
  let z : Pt := (nearest m h,m*nearest m h+h)
  have he := line_len (z := z) (m := m) (h := h) rfl
  change _ = _ + _ * (nearest m h - nearest m h)^2 at he
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  have hh : (nearest m h)^2 ≤ len2 z := le_add_of_nonneg_right (sq_nonneg _)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_radius {m h L t ρ x : ℝ} {z : Pt}
    (hr : radius2 m h < ρ^2) (hm : |m| ≤ L) (hx : |x - nearest m h| ≤ 3*t)
    (hz : z.2 = m*z.1+h) (ht : |z.1 - x| ≤ t) :
    len2 z ≤ ρ^2 + margin L t := by
  have hh : |z.1 - nearest m h| ≤ 4*t :=
    (abs_sub_le _ x _).trans ((add_le_add ht hx).trans_eq (by ring))
  have h₁ := sq_le_sq.mpr (hm.trans (le_abs_self L))
  have h₂ := sq_le_sq.mpr (hh.trans (le_abs_self (4*t)))
  rw [line_len hz]
  apply add_le_add hr.le
  exact (mul_le_mul (add_le_add le_rfl h₁) h₂ (sq_nonneg _) (by positivity)).trans_eq
    (by unfold margin; ring)
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reachDisk (A : Frame) := aperture A 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.inside (s : Survey P G F Y) :
    ∀ᶠ i in F, ∀ p : B.Node, len2 ((Y i).site P p) ≤ 3 →
      p ∈ (Y i).nodes B (reachDisk P.A) := by
  filter_upwards [s.pos,s.accurate 4 1 zero_lt_one] with i hr ha
  intro p hp
  have hs : ‖(Y i).site P p‖ ≤ 2 := le_of_sq_le_sq
    ((norm_sq_le _).trans (hp.trans (by norm_num))) (by norm_num)
  have h₁ : l1 ((Y i).site P p) ≤ (4:ℕ) :=
    (l1_le_norm _).trans (by push_cast;linarith)
  have h₂ : ‖(Y i).site P p - (Y i).pos P p‖ ≤ 1 :=
    (norm_le_l1 _).trans (ha.site p (.inr h₁))
  rw [norm_sub_rev] at h₂
  have h₃ : ‖(Y i).pos P p‖ ≤ 3 :=
    (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (by linarith)
  exact mem_nodes.mpr (scaledRank_le hr h₃)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepDisk
section SourceLineSections
open Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def detTest (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w r := (u 1 - u r) * w 0 + (u r - u 0) * w 1 + (u 0 - u 1) * w r
  map_add' _ _ := by funext r; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by
    funext r
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem detTest_eq (u w : Fin 3 → ℝ) (r : Fin 3) :
    detTest u w r = (u 1 - u r) * w 0 + (u r - u 0) * w 1 + (u 0 - u 1) * w r := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem detTest_affine (u : Fin 3 → ℝ) (a b : ℝ) :
    detTest u (fun r => a + b * u r) = 0 := by
  funext r
  rw [detTest_eq,Pi.zero_apply]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem detTest_join {u w : Fin 3 → ℝ} (h : detTest u w = 0) (hu : u 0 ≠ u 1) (r : Fin 3) :
    w r = w 0 + ((u r - u 0) / (u 1 - u 0)) * (w 1 - w 0) := by
  have he := congrFun h r
  rw [detTest_eq,Pi.zero_apply] at he
  have hn := sub_ne_zero.mpr hu.symm
  field_simp
  linarith
variable (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m h : Label → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Compatible (atRole : Site → Fin 3 → Label) (m : Label → ℝ) (w : Site → Fin 3 → ℝ) : Prop :=
  ∀ e, detTest (m ∘ atRole e) (w e) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def redrawings (atRole : Site → Fin 3 → Label) (m : Label → ℝ) : Submodule ℝ (Label → ℝ) := {
  carrier := {f | ∀ e, detTest (m ∘ atRole e) (f ∘ atRole e) = 0},
  zero_mem' := fun _ => map_zero _,
  smul_mem' := fun r _ hf e => (map_smul _ r _).trans
    ((congrArg (r • ·) (hf e)).trans (smul_zero _)), add_mem' := fun {_ _} hf hg e => (map_add _ _ _).trans
    ((congrArg₂ (· + ·) (hf e) (hg e)).trans (zero_add _)) }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_iff {a : Site → Fin 3 → Label} {u f : Label → ℝ} :
    f ∈ redrawings a u ↔ ∀ e, detTest (u ∘ a e) (f ∘ a e) = 0 := Iff.rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_one : (1 : Label → ℝ) ∈ redrawings atRole m := by
  rw [redraw_iff]
  intro e
  funext r
  simp only [detTest_eq,Function.comp_apply,Pi.one_apply,Pi.zero_apply]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_slope : m ∈ redrawings atRole m := by
  rw [redraw_iff]
  intro e
  funext r
  rw [detTest_eq,Pi.zero_apply]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Incident (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m h : Label → ℝ) : Prop :=
  ∀ e r, (X e).2 = m (atRole e r) * (X e).1 + h (atRole e r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_offset (hi : Incident atRole X m h) : h ∈ redrawings atRole m := by
  rw [redraw_iff]
  intro e
  have he : h ∘ atRole e = fun r => (X e).2 + (-(X e).1) * (m ∘ atRole e) r := by
    funext r
    simp only [Function.comp_apply]
    linarith [hi e r]
  rw [he,detTest_affine]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AffineSection (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ)
    (m f g : Label → ℝ) : Prop :=
  Compatible atRole m fun e r => f (atRole e r) + g (atRole e r) * (X e).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def QuadraticSection (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ)
    (m f g φ : Label → ℝ) : Prop :=
  Compatible atRole m fun e r => f (atRole e r) + g (atRole e r) * (X e).1 +
    φ (atRole e r) * (X e).1^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def GeneratedOne (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m h : Label → ℝ) : Prop :=
  ∀ f g, AffineSection atRole X m f g →
    ∃ u ∈ redrawings atRole m, ∃ v ∈ redrawings atRole m, ∃ w ∈ redrawings atRole m,
      f = u + h*w ∧ g = v + m*w
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def GeneratedTwo (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m : Label → ℝ) : Prop :=
  ∀ f g φ, QuadraticSection atRole X m f g φ →
    ∃ u ∈ redrawings atRole m, ∃ v ∈ redrawings atRole m, ∃ w ∈ redrawings atRole m,
      φ = u + m*v + m^2*w
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def VerticalRigidity (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m h : Label → ℝ) : Prop :=
  ∀ f g φ, QuadraticSection atRole X m f g φ → ∀ β : ℝ,
    (∀ i, m i ≠ 1 → φ i = β * (1 - m i) * (h i)^2) → β = 0 ∧ φ = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Rigid (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m h : Label → ℝ) : Prop where
  affine : GeneratedOne atRole X m h
  quadratic : GeneratedTwo atRole X m
  vertical : VerticalRigidity atRole X m h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
inductive ResidualCase (atRole : Site → Fin 3 → Label) (m h φ : Label → ℝ) : Prop
  | ordinary (a b c d : ℝ) (hd : 0 < d) (hac : b^2 < 4*a*c)
      (he : ∀ i, d * (φ i)^2 = (a + b * m i + c * (m i)^2)^3)
  | mixed (d : ℝ) (hd : d ≠ 0) (he : ∀ i, φ i = 0 ∨ φ i = d * (1 - m i)^3)
      (mark : ∀ e, (∃ r, φ (atRole e r) ≠ 0) ∧
        ∃ s, φ (atRole e s) = 0 ∧ m (atRole e s) ≠ 1)
  | upper (α β : ℝ) (hn : α ≠ 0 ∨ β ≠ 0 ∨ φ ≠ 0)
      (he : ∀ i, m i ≠ 1 → (1 - m i) * φ i =
        α * (m i)^4 + β * (1 - m i)^2 * (h i)^2)
end OrchardTriple.FiniteRank
end
end SourceLineSections
section SourcePartitionRank
open MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple
variable {σ ι : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalLin (S : Finset (σ → ℝ)) : MvPolynomial σ ℝ →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun x => (aeval x.val).toLinearMap
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem evalLin_apply (S : Finset (σ → ℝ)) (p : MvPolynomial σ ℝ) (x : S) :
    evalLin S p x = eval x.val p := by
  change aeval x.val p = _
  rw [aeval_eq_eval]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalSpace (S : Finset (σ → ℝ)) (D : ℕ) : Submodule ℝ (S → ℝ) :=
  (restrictTotalDegree σ ℝ D).map (evalLin S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalRank (S : Finset (σ → ℝ)) (D : ℕ) : ℕ := Module.finrank ℝ (evalSpace S D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def signs (p : ι → MvPolynomial σ ℝ) (x : σ → ℝ) : ι → SignType :=
  fun i => SignType.sign (eval x (p i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_evalSpace {S : Finset (σ → ℝ)} {D : ℕ} {f : S → ℝ} :
    f ∈ evalSpace S D ↔ ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ D ∧ evalLin S p = f := by
  simp only [evalSpace,Submodule.mem_map,mem_restrictTotalDegree]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalSpace_mono (S : Finset (σ → ℝ)) {D E : ℕ} (h : D ≤ E) :
    evalSpace S D ≤ evalSpace S E := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := mem_evalSpace.mp hf
  exact mem_evalSpace.mpr ⟨p,hp.trans h,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalRank_mono (S : Finset (σ → ℝ)) {D E : ℕ} (h : D ≤ E) :
    evalRank S D ≤ evalRank S E :=
  Submodule.finrank_mono (evalSpace_mono S h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalRank_le_card (S : Finset (σ → ℝ)) (D : ℕ) : evalRank S D ≤ S.card := by
  simpa only [evalRank,Module.finrank_pi,Fintype.card_coe] using
    Submodule.finrank_le (evalSpace S D)
end OrchardTriple
end
end SourcePartitionRank
section SourcePartitionBlocks
open MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple
variable {T U σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalOn (x : T → σ → ℝ) (D : ℕ) : Submodule ℝ (T → ℝ) :=
  (restrictTotalDegree σ ℝ D).map (LinearMap.pi fun t => (aeval (x t)).toLinearMap)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_evalOn {x : T → σ → ℝ} {D : ℕ} {f : T → ℝ} :
    f ∈ evalOn x D ↔ ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ D ∧ (fun t => eval (x t) p) = f := by
  simp only [evalOn,Submodule.mem_map,mem_restrictTotalDegree,funext_iff,
    LinearMap.pi_apply,AlgHom.toLinearMap_apply,aeval_eq_eval]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_mono (x : T → σ → ℝ) {D E : ℕ} (h : D ≤ E) : evalOn x D ≤ evalOn x E := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  exact mem_evalOn.mpr ⟨p,hp.trans h,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_one (x : T → σ → ℝ) (D : ℕ) : (1 : T → ℝ) ∈ evalOn x D :=
  mem_evalOn.mpr ⟨1,by simp,funext fun _ => map_one _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_const (x : T → σ → ℝ) (D : ℕ) (r : ℝ) :
    (fun _ : T => r) ∈ evalOn x D :=
  mem_evalOn.mpr ⟨C r,by simp,funext fun _ => eval_C r⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_coord (x : T → σ → ℝ) (i : σ) : (fun t => x t i) ∈ evalOn x 1 :=
  mem_evalOn.mpr ⟨X i,(totalDegree_X i).le,funext fun _ => eval_X _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_mul_le (x : T → σ → ℝ) (D E : ℕ) :
    evalOn x D * evalOn x E ≤ evalOn x (D+E) := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  obtain ⟨q,hq,rfl⟩ := mem_evalOn.mp hg
  exact mem_evalOn.mpr ⟨p*q,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),
    funext fun _ => map_mul _ _ _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_mul_mem {x : T → σ → ℝ} {D E : ℕ} {f g : T → ℝ}
    (hf : f ∈ evalOn x D) (hg : g ∈ evalOn x E) : f*g ∈ evalOn x (D+E) :=
  evalOn_mul_le x D E (Submodule.mul_mem_mul hf hg)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evalPull (g : U → T) : (T → ℝ) →ₐ[ℝ] (U → ℝ) where
  toFun f := f ∘ g
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_comp (x : T → σ → ℝ) (g : U → T) (D : ℕ) :
    evalOn (x ∘ g) D = (evalOn x D).map (evalPull g).toLinearMap := by
  ext f
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp h
    exact ⟨_,mem_evalOn.mpr ⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
    exact mem_evalOn.mpr ⟨p,hp,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_subtype (S : Finset (σ → ℝ)) (D : ℕ) :
    evalOn (fun s : S => s.val) D = evalSpace S D := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_rank_le (x : T → σ → ℝ) (X : Finset (σ → ℝ)) (D : ℕ)
    (hx : ∀ t, x t ∈ X) :
    Module.finrank ℝ (evalOn x D) ≤ evalRank X D := by
  let g : T → X := fun t => ⟨x t,hx t⟩
  have he : evalOn x D = (evalSpace X D).map (evalPull g).toLinearMap :=
    evalOn_comp (fun s : X => s.val) g D
  rw [he]
  exact Submodule.finrank_map_le _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalRank_image [Fintype T] (x : T → σ → ℝ) (D : ℕ) :
    evalRank (Finset.univ.image x) D = Module.finrank ℝ (evalOn x D) := by
  let S := Finset.univ.image x
  apply le_antisymm _ (evalOn_rank_le x _ _ fun t => Finset.mem_image_of_mem x (Finset.mem_univ t))
  choose g _ hg using fun s : S => Finset.mem_image.mp s.property
  have he : x ∘ g = (fun s : S => s.val) := funext hg
  change Module.finrank ℝ (evalSpace S D) ≤ _
  rw [← evalOn_subtype,← he,evalOn_comp]
  exact Submodule.finrank_map_le _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_span_le {I A : Type*} [Fintype I] [AddCommGroup A] [Module ℝ A] (f : I → A) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card I := by
  apply (finrank_span_le_card _).trans
  simpa only [Set.toFinset_card] using Fintype.card_range_le f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem basis_span {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (V : Submodule ℝ A) :
    ∃ b : Fin (Module.finrank ℝ V) → A, Submodule.span ℝ (Set.range b) = V := by
  let b := Module.finBasis ℝ V
  refine ⟨V.subtype ∘ b,?_⟩
  have he : Set.range (V.subtype ∘ b) = V.subtype '' Set.range b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [he,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finrank_mul_le [Finite T] (U V : Submodule ℝ (T → ℝ)) :
    Module.finrank ℝ (U*V) ≤ Module.finrank ℝ U * Module.finrank ℝ V := by
  obtain ⟨u,hu⟩ := basis_span U
  obtain ⟨v,hv⟩ := basis_span V
  let f : Fin (Module.finrank ℝ U) × Fin (Module.finrank ℝ V) → T → ℝ :=
    fun p => u p.1 * v p.2
  have hs : U*V ≤ Submodule.span ℝ (Set.range f) := by
    conv_lhs => rw [← hu,← hv,Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro z ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  exact (Submodule.finrank_mono hs).trans
    ((rank_span_le f).trans (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def blockCost (σ : Type*) [Fintype σ] := 2*(3+2*Fintype.card σ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def signCost (σ : Type*) [Fintype σ] := (4*(3*Fintype.card σ+1))^(3*Fintype.card σ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_le (x : T → σ → ℝ) (V : ℕ → Submodule ℝ (T → ℝ)) (D : ℕ)
    (h₁ : 1 ∈ V 0) (hmono : Monotone V)
    (hmul : ∀ n < D, ∀ i, ∀ f ∈ V n, f * (fun t => x t i) ∈ V (n+1)) :
    evalOn x D ≤ V D := by
  let P (p : MvPolynomial σ ℝ) :=
    p.totalDegree ≤ D → (fun t => eval (x t) p) ∈ V p.totalDegree
  have hc : ∀ c : ℝ, P (C c) := by
    intro c _
    simp only [totalDegree_C,eval_C]
    have he : (fun _ : T => c) = c • (1 : T → ℝ) := by ext; simp
    rw [he]
    exact (V 0).smul_mem c h₁
  have hm (p : MvPolynomial σ ℝ) (i : σ) (hp : P p) : P (p * X i) := by
    intro hd
    by_cases hz : p = 0
    · simp [hz]
      exact (V 0).zero_mem
    have he := totalDegree_mul_of_isDomain hz (X_ne_zero i)
    rw [totalDegree_X] at he
    rw [he] at hd ⊢
    simp only [map_mul,eval_X]
    exact hmul _ hd i _ (hp (Nat.le_of_succ_le hd))
  intro f hf
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  have he : (fun t => eval (x t) p) =
      ∑ a ∈ p.support, fun t => eval (x t) (monomial a (p.coeff a)) := by
    funext t
    conv_lhs => rw [p.as_sum]
    rw [map_sum,Finset.sum_apply]
  rw [he]
  refine (V D).sum_mem fun a ha => ?_
  have hd := (totalDegree_monomial_le a (p.coeff a)).trans ((le_totalDegree ha).trans hp)
  exact hmono hd (MvPolynomial.induction_on_monomial (motive := P) hc hm a (p.coeff a) hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_pow_mem {x : T → σ → ℝ} {D : ℕ} {f : T → ℝ} (hf : f ∈ evalOn x D)
    (n : ℕ) : f^n ∈ evalOn x (n*D) := by
  induction n with
  | zero => rw [pow_zero]; exact evalOn_one _ _
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact evalOn_mul_mem ih hf
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_substitution {τ : Type*} (x : T → σ → ℝ) (y : T → τ → ℝ) (D E : ℕ)
    (h : ∀ i, (fun t => y t i) ∈ evalOn x D) : evalOn y E ≤ evalOn x (E*D) := by
  apply evalOn_le y (fun n => evalOn x (n*D)) E (evalOn_one _ _)
  · exact fun _ _ he => evalOn_mono x (Nat.mul_le_mul_right _ he)
  · intro n _ i f hf
    rw [Nat.succ_mul]
    exact evalOn_mul_mem hf (h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem subspace_mul_mono {A B C D : Submodule ℝ (T → ℝ)}
    (h : A ≤ B) (h' : C ≤ D) : A * C ≤ B * D :=
  Submodule.mul_le.mpr fun _ hf _ hg => Submodule.mul_mem_mul (h hf) (h' hg)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem evalOn_pair {τ : Type*} (x : T → σ → ℝ) (y : T → τ → ℝ) (D : ℕ) :
    evalOn (fun t => Sum.elim (x t) (y t)) D ≤ evalOn x D * evalOn y D := by
  apply evalOn_le _ (fun n => evalOn x n * evalOn y n) D
  · simpa only [one_mul] using Submodule.mul_mem_mul (evalOn_one x 0) (evalOn_one y 0)
  · exact fun _ _ h => subspace_mul_mono (evalOn_mono x h) (evalOn_mono y h)
  · rintro n _ (i | j) f hf
    · have h := Submodule.mul_mem_mul hf (evalOn_coord x i)
      rw [mul_right_comm] at h
      exact subspace_mul_mono (evalOn_mul_le x n 1) (evalOn_mono y (Nat.le_succ n)) h
    · have h := Submodule.mul_mem_mul hf (evalOn_coord y j)
      rw [mul_assoc] at h
      exact subspace_mul_mono (evalOn_mono x (Nat.le_succ n)) (evalOn_mul_le y n 1) h
end OrchardTriple
end
end SourcePartitionBlocks
section SourceSecantCoeff
open MvPolynomial Finset Module
open scoped Classical
noncomputable section
namespace OrchardTriple
variable {T σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def joinPoint (x y : σ → ℝ) (u : ℝ) : σ → ℝ := x + u • (y - x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Secant (p : MvPolynomial σ ℝ) (x y z : σ → ℝ) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  atX : eval x p = 0
  atY : eval y p = 0
  atZ : eval z p = 0
  col : ∃ u : ℝ, z = joinPoint x y u
  nz : ∃ t : ℝ, eval (joinPoint x y t) p ≠ 0
namespace Secants
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def two (x y : T → σ → ℝ) (d : ℕ) := evalOn x d * evalOn y d
variable (x y : T → σ → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_mono : Monotone (two x y) :=
  fun _ _ h => subspace_mul_mono (evalOn_mono x h) (evalOn_mono y h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_mul (d e : ℕ) : two x y d * two x y e ≤ two x y (d+e) := by
  unfold two
  rw [mul_mul_mul_comm]
  exact subspace_mul_mono (evalOn_mul_le _ _ _) (evalOn_mul_le _ _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_one (d : ℕ) : 1 ∈ two x y d := by
  simpa only [two,one_mul] using Submodule.mul_mem_mul (evalOn_one x d) (evalOn_one y d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_x (i : σ) : (fun t => x t i) ∈ two x y 1 := by
  simpa only [two,mul_one] using Submodule.mul_mem_mul (evalOn_coord x i) (evalOn_one y 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_diff (i : σ) : (fun t => y t i - x t i) ∈ two x y 1 := by
  apply (two x y 1).sub_mem _ (two_x x y i)
  simpa only [two,one_mul] using Submodule.mul_mem_mul (evalOn_one x 1) (evalOn_coord y i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expands (d : ℕ) : Submodule ℝ (T × ℝ → ℝ) := {
  carrier := {f | ∃ a : ℕ → T → ℝ, (∀ i, a i ∈ two x y d) ∧
    ∀ t u, f (t,u) = ∑ i ∈ range (d+1), a i t * u^i},
  zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩,
  smul_mem' := by
    rintro r f ⟨a,ha,ha'⟩
    exact ⟨fun i => r • a i,fun i => Submodule.smul_mem _ r (ha i),
      by simp [ha',Finset.mul_sum,mul_assoc]⟩, add_mem' := by
    rintro f g ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨fun i => a i + b i,fun i => Submodule.add_mem _ (ha i) (hb i),
      by simp [ha',hb',add_mul,sum_add_distrib]⟩ }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expands_one : 1 ∈ expands x y 0 :=
  ⟨fun _ => 1,fun _ => two_one x y 0,by simp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expands_mono : Monotone (expands x y) := by
  apply monotone_nat_of_le_succ
  rintro d f ⟨a,ha,he⟩
  let b (i : ℕ) := if i < d+1 then a i else 0
  refine ⟨b,fun i => ?_,fun t u => ?_⟩
  · unfold b
    split
    · exact two_mono x y (Nat.le_succ d) (ha _)
    · exact Submodule.zero_mem _
  rw [sum_range_succ,he]
  have hb : b (d+1) = 0 := if_neg (by omega)
  rw [hb,Pi.zero_apply,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [show b i = a i from if_pos (mem_range.mp hi)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expands_mul (d : ℕ) (j : σ) (f : T × ℝ → ℝ) (hf : f ∈ expands x y d) :
    f * (fun w => joinPoint (x w.1) (y w.1) w.2 j) ∈ expands x y (d+1) := by
  obtain ⟨a,ha,he⟩ := hf
  let b (i : ℕ) := if i < d+1 then a i * (fun t => x t j) else 0
  let c (i : ℕ) := if i = 0 then 0 else a (i-1) * (fun t => y t j - x t j)
  refine ⟨fun i => b i + c i,fun i => (two x y _).add_mem ?_ ?_,fun t u => ?_⟩
  · unfold b
    split
    · exact two_mul x y d 1 (Submodule.mul_mem_mul (ha _) (two_x x y j))
    · exact Submodule.zero_mem _
  · unfold c
    split
    · exact Submodule.zero_mem _
    · exact two_mul x y d 1 (Submodule.mul_mem_mul (ha _) (two_diff x y j))
  change f (t,u) * (x t j + u * (y t j - x t j)) = _
  rw [he,mul_add,Finset.sum_mul,Finset.sum_mul]
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ (f := fun i => b i t * u^i)]
    simp only [b,lt_self_iff_false,if_false,Pi.zero_apply,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi),Pi.mul_apply]
    ring
  · rw [sum_range_succ' (f := fun i => c i t * u^i)]
    simp only [c,add_eq_zero,one_ne_zero,and_false,if_false,add_tsub_cancel_right,
      if_true,Pi.zero_apply,zero_mul,add_zero,Pi.mul_apply,pow_succ]
    apply sum_congr rfl
    intros
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_form (p : MvPolynomial σ ℝ) (b : ℕ) (hp : p.totalDegree ≤ b) :
    ∃ a : ℕ → T → ℝ, (∀ i, a i ∈ two x y b) ∧
      ∀ t u, eval (joinPoint (x t) (y t) u) p = ∑ i ∈ range (b+1), a i t * u^i := by
  let g (w : T × ℝ) := joinPoint (x w.1) (y w.1) w.2
  exact evalOn_le g (expands x y) b (expands_one x y) (expands_mono x y)
    (fun n _ => expands_mul x y n) (mem_evalOn.mpr ⟨p,hp,rfl⟩)
end Secants
end OrchardTriple
end
end SourceSecantCoeff
section SourceSlopeData
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Slope
variable {Site Label σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SpanClosed (atRole : Site → Fin 3 → Label) (v : Label → σ → ℝ) (b : ℕ) : Prop :=
  ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ b →
    (∀ i, MvPolynomial.eval (v i) p = 0) →
    ∀ e t, MvPolynomial.eval (joinPoint (v (atRole e 0)) (v (atRole e 1)) t) p = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ProductSupport (v : Label → σ → ℝ) (h : Label → ℝ) : Prop :=
  ∀ f g k : Label → ℝ, f ∈ evalOn v 4 → g ∈ evalOn v 4 → k ∈ evalOn v 4 →
    (∀ i, f i + h i * g i + (h i)^2 * k i = 0) → f = 0 ∧ g = 0 ∧ k = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def piece (r : ℕ) (p : Polynomial ℝ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (r+1), p.coeff j * x^(r-j) * y^j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Represents (m h : Label → ℝ) (v : Label → σ → ℝ) (d D : ℕ)
    (target : Label → ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Label → Polynomial ℝ,
    (∀ r ≤ D, ∀ i, (P r i).natDegree ≤ r) ∧
    (∀ r ≤ D, ∀ j, (fun i => (P r i).coeff j) ∈ evalOn v 1) ∧
    (∀ r ≤ D, d < r → ∀ i, (P r i).eval (m i) = 0) ∧
    (∀ r ≤ D, d+1 < r → ∀ i, (P r i).derivative.eval (m i) = 0) ∧
    ∀ i x, target i x = ∑ r ∈ range (D+1), piece r (P r i) x (m i * x + h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AffineRepresented (atRole : Site → Fin 3 → Label) (X : Site → ℝ × ℝ)
    (m h : Label → ℝ) (v : Label → σ → ℝ) (D : ℕ) : Prop :=
  ∀ f g, AffineSection atRole X m f g →
    Represents m h v 1 D (fun i x => f i + g i * x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ConstantRepresented (atRole : Site → Fin 3 → Label)
    (m h : Label → ℝ) (v : Label → σ → ℝ) (D : ℕ) : Prop :=
  ∀ f ∈ redrawings atRole m, Represents m h v 0 D (fun i _ => f i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Frame (atRole : Site → Fin 3 → Label) (m : Label → ℝ)
    (v : Label → σ → ℝ) (D : ℕ) : Prop where
  high : 2 ≤ D
  used : ∀ i, ∃ e r, atRole e r = i
  transverse : ∀ e, Function.Injective (m ∘ atRole e)
  redraw : ∀ j, (fun i => v i j) ∈ redrawings atRole m
  slope : m ∈ evalOn v 1
  closed : SpanClosed atRole v (D+1)
end OrchardTriple.FiniteRank.Slope
end
end SourceSlopeData
section SourceMomentData
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pt := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Poly := MvPolynomial (Fin 2) ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def value (p : Poly) (z : Pt) : ℝ := eval ![z.1,z.2] p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shell (ρ : ℝ) : Poly := C (ρ^2) - X 0^2 - X 1^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def disk (ρ : ℝ) := {z : Pt | 0 < ρ^2 - z.1^2 - z.2^2}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weight (ρ : ℝ) (z : Pt) : ℝ := max 0 (ρ^2 - z.1^2 - z.2^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weighted (ρ : ℝ) (p : Poly) (z : Pt) : ℝ := weight ρ z * value p z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dSlope (m : ℝ) (p : Poly) : Poly := pderiv 0 p + C m * pderiv 1 p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def test (ρ : ℝ) (d : ℕ) (m : ℝ) (p : Poly) : Pt → ℝ :=
  (disk ρ).indicator (value ((dSlope m)^[d+1] (shell ρ ^ (d+2) * p)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def proj [Fintype σ] (a : σ → ℝ) (G : σ → Poly) : Poly := ∑ j, C (a j) * G j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Positive [Fintype σ] (M : σ → σ → ℝ) : Prop :=
  ∀ x : σ → ℝ, x ≠ 0 → 0 < ∑ j, (∑ k, M j k * x k) * x j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Annihilates [Fintype σ] (ρ : ℝ) (d : ℕ) {Label : Type*} (m : Label → ℝ)
    (v : Label → σ → ℝ) (F : σ → (Pt → ℝ) → ℝ) : Prop :=
  ∀ i p, ∑ j, v i j * F j (test ρ d (m i) p) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Orthogonal [Fintype σ] (ρ : ℝ) (d : ℕ) {Label : Type*} (m : Label → ℝ)
    (v : Label → σ → ℝ) (M : σ → σ → ℝ) (F : σ → (Pt → ℝ) → ℝ) : Prop :=
  ∀ G : σ → Poly, (∀ j, (G j).totalDegree ≤ d+1) →
    (∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) →
    ∑ j, F j (weighted ρ (proj (M j) G)) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_ext {p q : Poly} (h : ∀ z, value p z = value q z) : p = q := by
  apply MvPolynomial.funext
  intro u
  have he : ![u 0,u 1] = u := by funext i; fin_cases i <;> rfl
  have hh := h (u 0,u 1)
  unfold value at hh
  exact he ▸ hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_shell (ρ : ℝ) (z : Pt) : value (shell ρ) z = ρ^2 - z.1^2 - z.2^2 := by
  simp [value,shell]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_add (p q : Poly) (z : Pt) : value (p+q) z = value p z + value q z := map_add _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_sub (p q : Poly) (z : Pt) : value (p-q) z = value p z - value q z := map_sub _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_mul (p q : Poly) (z : Pt) : value (p*q) z = value p z * value q z := map_mul _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_zero (z : Pt) : value 0 z = 0 := map_zero _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_pow (p : Poly) (k : ℕ) (z : Pt) : value (p^k) z = (value p z)^k := map_pow _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_C (c : ℝ) (z : Pt) : value (C c) z = c := eval_C _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_smul (c : ℝ) (p : Poly) (z : Pt) : value (c • p) z = c * value p z := by
  rw [← C_mul',value_mul,value_C]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_proj [Fintype σ] (a : σ → ℝ) (G : σ → Poly) (z : Pt) :
    value (proj a G) z = ∑ j, a j * value (G j) z := by
  simp only [proj,value,map_sum,map_mul,eval_C]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_add (ρ : ℝ) (p q : Poly) :
    weighted ρ (p+q) = weighted ρ p + weighted ρ q := by
  funext z
  rw [Pi.add_apply,weighted,value_add,mul_add]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_smul (ρ c : ℝ) (p : Poly) :
    weighted ρ (c • p) = c • weighted ρ p := by
  funext z
  rw [Pi.smul_apply,smul_eq_mul,weighted,value_smul,weighted,mul_left_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_off {ρ : ℝ} (p : Poly) {z : Pt} (hz : z ∉ disk ρ) :
    weighted ρ p z = 0 := by
  unfold weighted weight
  rw [max_eq_left (le_of_not_gt hz),zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_off {ρ : ℝ} (d : ℕ) (m : ℝ) (p : Poly) {z : Pt} (hz : z ∉ disk ρ) :
    test ρ d m p z = 0 := Set.indicator_of_notMem hz _
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentData
section SourceMomentPoly
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_proj [Fintype σ] {G : σ → Poly} {D : ℕ}
    (hG : ∀ j, (G j).totalDegree ≤ D) (a : σ → ℝ) : (proj a G).totalDegree ≤ D := by
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j _ => (totalDegree_mul _ _).trans
    (by rw [totalDegree_C,zero_add]; exact hG j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_pderiv (i : Fin 2) (p : Poly) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  unfold totalDegree
  apply Finset.sup_le
  intro s hs
  have hh : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff,coeff_pderiv] at hs
    exact mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have he : (s + Finsupp.single i 1).degree ≤ p.totalDegree := le_totalDegree hh
  rw [map_add,Finsupp.degree_single] at he
  change s.degree ≤ p.totalDegree - 1
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_dSlope (m : ℝ) (p : Poly) :
    (dSlope m p).totalDegree ≤ p.totalDegree - 1 := by
  refine (totalDegree_add _ _).trans (max_le (degree_pderiv _ _) ?_)
  rw [C_mul']
  exact (totalDegree_smul_le _ _).trans (degree_pderiv _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_iterate (m : ℝ) (p : Poly) (k : ℕ) :
    ((dSlope m)^[k] p).totalDegree ≤ p.totalDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (degree_dSlope _ _).trans (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dSlope_add (m : ℝ) (p q : Poly) :
    dSlope m (p+q) = dSlope m p + dSlope m q := by
  simp only [dSlope,map_add]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dSlope_C_mul (m c : ℝ) (p : Poly) :
    dSlope m (C c * p) = C c * dSlope m p := by
  simp only [dSlope,pderiv_C_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dSlope_mul (m : ℝ) (p q : Poly) :
    dSlope m (p*q) = dSlope m p * q + p * dSlope m q := by
  simp only [dSlope,pderiv_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dSlope_C (m c : ℝ) : dSlope m (C c) = 0 := by
  simp only [dSlope,pderiv_C,mul_zero,add_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dSlope_vertical (m : ℝ) (p : Poly) :
    dSlope m (pderiv 1 p) = pderiv 1 (dSlope m p) := by
  have h : pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p) := by
    ext s
    simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne
      (by decide : (0 : Fin 2) ≠ 1),Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
    rw [add_right_comm]
    ring
  simp only [dSlope,map_add,pderiv_C_mul,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem iterate_vertical (m : ℝ) (p : Poly) (k : ℕ) :
    (dSlope m)^[k] (pderiv 1 p) = pderiv 1 ((dSlope m)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,dSlope_vertical,Function.iterate_succ_apply']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def line (m h : ℝ) : Poly →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C m * Polynomial.X + Polynomial.C h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_eval (m h : ℝ) (p : Poly) (x : ℝ) :
    (line m h p).eval x = value p (x,m*x+h) := by
  suffices hh : (Polynomial.evalRingHom x).comp (line m h) = eval ![x,m*x+h] from
    DFunLike.congr_fun hh p
  apply ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,line,eval₂Hom_C,Polynomial.coe_evalRingHom,
      Polynomial.eval_C,eval_C]
  · intro i
    fin_cases i <;> simp [line]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_derivative (m h : ℝ) (p : Poly) :
    (line m h p).derivative = line m h (dSlope m p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [dSlope_C,map_zero,line,eval₂Hom_C,Polynomial.derivative_C]
  | add p q hp hq => rw [map_add,Polynomial.derivative_add,hp,hq,dSlope_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,hp,dSlope_mul,map_add,map_mul,map_mul]
    congr 2
    fin_cases i <;> simp [line,dSlope]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_iterate (m h : ℝ) (p : Poly) (k : ℕ) :
    Polynomial.derivative^[k] (line m h p) = line m h ((dSlope m)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,line_derivative,Function.iterate_succ_apply']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uni_degree {p : Polynomial ℝ} {d : ℕ}
    (h : Polynomial.derivative^[d+1] p = 0) : p.natDegree ≤ d := by
  induction d generalizing p with
  | zero => exact (Polynomial.derivative_eq_zero.mp h).le
  | succ d ih =>
    rw [Function.iterate_succ_apply] at h
    have hh := ih h
    rw [Polynomial.natDegree_derivative] at hh
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_degree {m : ℝ} {p : Poly} {d : ℕ}
    (h : (dSlope m)^[d+1] p = 0) (t : ℝ) : (line m t p).natDegree ≤ d :=
  uni_degree (by rw [line_iterate,h,map_zero])
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentPoly
section SourceMomentExpansion
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def axis (i : Fin 2) : Polynomial ℝ := ![1,Polynomial.X] i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def radial : Poly →+* Polynomial (Polynomial ℝ) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) (fun i => Polynomial.C (axis i) * Polynomial.X)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def component (p : Poly) (r : ℕ) := (radial p).coeff r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem radial_degree (p : Poly) : (radial p).natDegree ≤ p.totalDegree := by
  let R (p : Poly) := (radial p).natDegree ≤ p.totalDegree
  have hc (c : ℝ) : R (C c) := by
    simp only [R,radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.natDegree_C,totalDegree_C,le_refl]
  have hx (q : Poly) (i : Fin 2) (h : R q) : R (q * X i) := by
    unfold R
    by_cases hz : q = 0
    · simp [hz]
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X,map_mul]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add h ?_)
    rw [radial,eval₂Hom_X']
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
  conv_lhs => rw [p.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  have h := induction_on_monomial (motive := R) hc hx s (p.coeff s)
  exact (show (radial (monomial s (p.coeff s))).natDegree ≤ _ from h).trans
    ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_C (c : ℝ) (r : ℕ) :
    component (C c) r = if r = 0 then Polynomial.C c else 0 := by
  rw [component,radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_add (p q : Poly) (r : ℕ) :
    component (p+q) r = component p r + component q r := by
  rw [component,map_add,Polynomial.coeff_add]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_mul_zero (p : Poly) (i : Fin 2) :
    component (p * X i) 0 = 0 := by
  rw [component,map_mul,radial,eval₂Hom_X',← mul_assoc,Polynomial.coeff_mul_X_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_mul (p : Poly) (i : Fin 2) (r : ℕ) :
    component (p * X i) (r+1) = component p r * axis i := by
  rw [component,map_mul,radial,eval₂Hom_X',← mul_assoc,Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_degree (p : Poly) (r : ℕ) : (component p r).natDegree ≤ r := by
  induction p using MvPolynomial.induction_on generalizing r with
  | C a => rw [component_C]; split <;> simp
  | add p q hp hq =>
    rw [component_add]
    exact Polynomial.natDegree_add_le_of_degree_le (hp r) (hq r)
  | mul_X p i hp =>
    cases r with
    | zero => rw [component_mul_zero,Polynomial.natDegree_zero]
    | succ r =>
      rw [component_mul]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp r)
        (by fin_cases i <;> simp [axis]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_coeff (p : Poly) (r : ℕ) (m : ℝ) :
    (line m 0 p).coeff r = (component p r).eval m := by
  have he : line m 0 = (Polynomial.mapRingHom (Polynomial.evalRingHom m)).comp radial := by
    apply ringHom_ext
    · intro a
      simp only [line,radial,RingHom.comp_apply,eval₂Hom_C,Polynomial.coe_mapRingHom,
        Polynomial.map_C,Polynomial.coe_evalRingHom,Polynomial.eval_C]
    · intro i
      fin_cases i <;> simp [line,radial,axis]
  rw [he,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_vertical (p : Poly) (r : ℕ) :
    (component p (r+1)).derivative = component (pderiv 1 p) r := by
  induction p using MvPolynomial.induction_on generalizing r with
  | C a =>
    rw [component_C,pderiv_C,if_neg (Nat.succ_ne_zero _),map_zero]
    simp [component]
  | add p q hp hq =>
    rw [component_add,Polynomial.derivative_add,hp,hq,map_add,component_add]
  | mul_X p i hp =>
    have hz : (component p 0).derivative = 0 :=
      Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero (component_degree p 0))
    rw [component_mul,pderiv_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),mul_zero,add_zero]
      cases r with
      | zero => rw [component_mul_zero,show axis 0 = 1 from rfl,mul_one,hz]
      | succ r => rw [component_mul,show axis 0 = 1 from rfl,mul_one,mul_one,hp]
    · rw [pderiv_X_self,mul_one,component_add,show axis 1 = Polynomial.X from rfl,
        Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
      cases r with
      | zero => rw [component_mul_zero,hz,zero_mul]
      | succ r => rw [component_mul,hp,show axis 1 = Polynomial.X from rfl]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem component_coeff_proj [Fintype σ] (a : σ → ℝ) (G : σ → Poly) (r k : ℕ) :
    (component (proj a G) r).coeff k = ∑ j, a j * (component (G j) r).coeff k := by
  simp only [component,proj,map_sum,map_mul,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_degree_radial (p : Poly) (m : ℝ) :
    (line m 0 p).natDegree ≤ (radial p).natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [line_coeff,component,Polynomial.coeff_eq_zero_of_natDegree_lt hk,Polynomial.eval_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem piece_on_ray (p : Poly) (r : ℕ) (x m : ℝ) :
    Slope.piece r (component p r) x (m*x) = (component p r).eval m * x^r := by
  rw [Slope.piece,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (component_degree p r)),sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_pow]
  calc
    _ = (component p r).coeff j * m^j * (x^(r-j)*x^j) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_expand {p : Poly} {D : ℕ} (h : (radial p).natDegree ≤ D) (x y : ℝ) :
    value p (x,y) = ∑ r ∈ range (D+1), Slope.piece r (component p r) x y := by
  have he (u : ℝ) (hu : u ≠ 0) :
      value p (u,y) = ∑ r ∈ range (D+1), Slope.piece r (component p r) u y := by
    let m := y/u
    have hym : m*u = y := div_mul_cancel₀ _ hu
    have hdeg := (line_degree_radial p m).trans h
    have hh := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) u
    rw [line_eval,add_zero,hym] at hh
    refine hh.trans (sum_congr rfl fun r _ => ?_)
    rw [line_coeff,← piece_on_ray,hym]
  have hc : Continuous (fun t => value p (t,y)) := by
    apply p.continuous_eval.comp (show Continuous (fun t => (![t,y] : Fin 2 → ℝ)) from ?_)
    exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have hc' : Continuous (fun t => ∑ r ∈ range (D+1), Slope.piece r (component p r) t y) := by
    unfold Slope.piece
    fun_prop
  exact closure_minimal (s := ({0} : Set ℝ)ᶜ) (fun u hu => he u hu)
    (isClosed_eq hc hc') (dense_compl_singleton 0 x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_of_components {p : Poly} {D : ℕ}
    (h : ∀ r > D, component p r = 0) : p.totalDegree ≤ D := by
  have hd : (radial p).natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h
  let term (r j : ℕ) : Poly :=
    C ((component p r).coeff j) * X 0^(r-j) * X 1^j
  have he : p = ∑ r ∈ range (D+1), ∑ j ∈ range (r+1), term r j := by
    apply value_ext
    rintro ⟨x,y⟩
    rw [value_expand hd]
    simp [value,term,Slope.piece]
  rw [he]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold term
  refine (totalDegree_mul _ _).trans ?_
  rw [C_mul',totalDegree_X_pow]
  exact (Nat.add_le_add_right ((totalDegree_smul_le _ _).trans (totalDegree_X_pow _ _).le) j).trans
    (by rw [Nat.sub_add_cancel hj']; exact hr')
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentExpansion
section SourceSlopeSpan
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Slope
variable {Site Label σ : Type*}
variable {atRole : Site → Fin 3 → Label} {m : Label → ℝ}
    {v : Label → σ → ℝ} {D : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linear_le (x : Label → σ → ℝ) (V : Submodule ℝ (Label → ℝ)) (h : 1 ∈ V)
    (hx : ∀ j, (fun i => x i j) ∈ V) : evalOn x 1 ≤ V := by
  let W : ℕ → Submodule ℝ (Label → ℝ) := fun n => if n = 0 then 1 else V
  change evalOn x 1 ≤ W 1
  apply evalOn_le
  · exact Submodule.one_le.mp (le_refl (1 : Submodule ℝ (Label → ℝ)))
  · intro a b hab
    unfold W
    split_ifs with ha hb
    · exact le_rfl
    · exact Submodule.one_le.mpr h
    · omega
    · exact le_rfl
  · intro n hn j f hf
    have hz : n = 0 := by omega
    subst n
    change f ∈ (1 : Submodule ℝ (Label → ℝ)) at hf
    have hm := Submodule.mul_mem_mul hf (hx j)
    rw [one_mul] at hm
    exact hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.redraw_linear (H : Frame atRole m v D) :
    evalOn v 1 ≤ redrawings atRole m :=
  linear_le _ _ (redraw_one _ _) H.redraw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Expanded (Site Label : Type*) := Label ⊕ Site × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extValue {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a : Site → Fin 3 → Label) (f : Label → M) : Expanded Site Label → M :=
  Sum.elim f (fun w => f (a w.1 0) + w.2 • (f (a w.1 1) - f (a w.1 0)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extPoint (a : Site → Fin 3 → Label) (x : Label → σ → ℝ) :
    Expanded Site Label → σ → ℝ := extValue a x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extPoint_inr (e : Site) (t : ℝ) :
    extPoint atRole v (.inr (e,t)) =
      joinPoint (v (atRole e 0)) (v (atRole e 1)) t := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_inr (f : Label → ℝ) (e : Site) (t : ℝ) :
    extValue atRole f (.inr (e,t)) =
      f (atRole e 0) + t * (f (atRole e 1) - f (atRole e 0)) := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extLin (a : Site → Fin 3 → Label) :
    (Label → ℝ) →ₗ[ℝ] (Expanded Site Label → ℝ) where
  toFun := extValue a
  map_add' f g := by
    funext w
    rcases w with i | ⟨e,t⟩
    · rfl
    · simp only [Pi.add_apply,ext_inr]
      ring
  map_smul' c f := by
    funext w
    rcases w with i | ⟨e,t⟩
    · rfl
    · simp only [Pi.smul_apply,ext_inr,smul_eq_mul,RingHom.id_apply]
      ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_mem {f : Label → ℝ} (hf : f ∈ evalOn v 1) :
    extValue atRole f ∈ evalOn (extPoint atRole v) 1 := by
  have he : evalOn (extPoint atRole v) 1 ≤ (extLin atRole).range := by
    apply linear_le
    · refine ⟨1,?_⟩
      change extValue atRole (1 : Label → ℝ) = 1
      funext w
      rcases w with i | ⟨e,t⟩
      · rfl
      · simp only [ext_inr,Pi.one_apply,sub_self,mul_zero,add_zero]
    · exact fun j => ⟨fun i => v i j,funext fun w => by cases w <;> rfl⟩
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  let F := fun w => MvPolynomial.eval (extPoint atRole v w) p
  have hF : F ∈ evalOn (extPoint atRole v) 1 := mem_evalOn.mpr ⟨p,hp,rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.mem_range.mp (he hF)
  have he' : g = fun i => MvPolynomial.eval (v i) p :=
    funext fun i => congrFun hg (.inl i)
  rw [← he']
  change extValue atRole g = F at hg
  rw [hg]
  exact hF
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.ext_zero (H : Frame atRole m v D) {n : ℕ} (hn : n ≤ D+1)
    {F : Expanded Site Label → ℝ} (hf : F ∈ evalOn (extPoint atRole v) n)
    (hz : ∀ i, F (.inl i) = 0) (e : Site) (t : ℝ) : F (.inr (e,t)) = 0 := by
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  exact H.closed p (hp.trans hn) hz e t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ratio (a : Site → Fin 3 → Label) (m : Label → ℝ) (e : Site) (t : ℝ) : ℝ :=
  (t - m (a e 0)) / (m (a e 1) - m (a e 0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.distinct (H : Frame atRole m v D) (e : Site) :
    m (atRole e 1) - m (atRole e 0) ≠ 0 :=
  sub_ne_zero.mpr fun h => (by decide : (1 : Fin 3) ≠ 0) (H.transverse e h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.at_slope (H : Frame atRole m v D) (e : Site) (t : ℝ) :
    extValue atRole m (.inr (e,ratio atRole m e t)) = t := by
  rw [ext_inr,ratio,div_mul_cancel₀ _ (H.distinct e)]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.redraw_at (H : Frame atRole m v D) {f : Label → ℝ}
    (hf : f ∈ evalOn v 1) (e : Site) (r : Fin 3) :
    extValue atRole f (.inr (e,ratio atRole m e (m (atRole e r)))) = f (atRole e r) := by
  rw [ext_inr,ratio]
  exact (detTest_join (redraw_iff.mp (H.redraw_linear hf) e)
      (fun h => H.distinct e (sub_eq_zero.mpr h.symm)) r).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.extPoint_at (H : Frame atRole m v D) (e : Site) (r : Fin 3) :
    extPoint atRole v (.inr (e,ratio atRole m e (m (atRole e r)))) = v (atRole e r) :=
  funext fun j => H.redraw_at (evalOn_coord _ j) e r
open Polynomial
variable {P : Label → Polynomial ℝ} {r : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_coeff (a : Site → Fin 3 → Label) (P : Label → Polynomial ℝ) (j : ℕ)
    (w : Expanded Site Label) :
    (extValue a P w).coeff j = extValue a (fun i => (P i).coeff j) w := by
  rcases w with i | ⟨e,t⟩
  · rfl
  · simp only [extValue,Sum.elim_inr,coeff_add,Polynomial.coeff_smul,coeff_sub]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_derivative (a : Site → Fin 3 → Label) (P : Label → Polynomial ℝ)
    (w : Expanded Site Label) :
    derivative (extValue a P w) = extValue a (fun i => derivative (P i)) w := by
  rcases w with i | ⟨e,t⟩
  · rfl
  · simp only [extValue,Sum.elim_inr,map_add,map_smul,map_sub]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_degree (a : Site → Fin 3 → Label) (hd : ∀ i, (P i).natDegree ≤ r)
    (w : Expanded Site Label) : (extValue a P w).natDegree ≤ r := by
  rcases w with i | ⟨e,t⟩
  · exact hd _
  · apply natDegree_add_le_of_degree_le (hd _)
    exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hd _) (hd _)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_mem (hm : m ∈ evalOn v 1)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r) :
    (fun i => (P i).eval (m i)) ∈ evalOn v (r+1) := by
  have he : (fun i => (P i).eval (m i)) =
      ∑ j ∈ range (r+1), (fun i => (P i).coeff j) * m^j := by
    funext i
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd i)),Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Pi.mul_apply,Pi.pow_apply]
  rw [he]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h : 1 + j*1 ≤ r+1 := by rw [mul_one,add_comm]; exact mem_range.mp hj
  exact evalOn_mono v h (evalOn_mul_mem (hc j) (evalOn_pow_mem hm j))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.extend_eval (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r) (hz : ∀ i, (P i).eval (m i) = 0)
    (e : Site) (t : ℝ) :
    (extValue atRole P (.inr (e,ratio atRole m e t))).eval t = 0 := by
  have he (j : ℕ) : (fun w => (extValue atRole P w).coeff j) ∈
      evalOn (extPoint atRole v) 1 := by
    simp_rw [ext_coeff]
    exact ext_mem (hc j)
  have hh := eval_mem (ext_mem H.slope) he (ext_degree atRole hd)
  have h := H.ext_zero (Nat.succ_le_succ hr) hh hz e (ratio atRole m e t)
  rwa [H.at_slope e t] at h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.extend_deriv (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r) (hz : ∀ i, (P i).derivative.eval (m i) = 0)
    (e : Site) (t : ℝ) :
    (extValue atRole P (.inr (e,ratio atRole m e t))).derivative.eval t = 0 := by
  have hc' (j : ℕ) : (fun i => (P i).derivative.coeff j) ∈ evalOn v 1 := by
    have hh := Submodule.smul_mem (evalOn v 1) ((j : ℝ)+1) (hc (j+1))
    simpa only [coeff_derivative,Pi.smul_def,smul_eq_mul,mul_comm] using hh
  have hd' i := (natDegree_derivative_le (P i)).trans ((Nat.sub_le _ _).trans (hd i))
  rw [ext_derivative]
  exact H.extend_eval hr hc' hd' hz e t
end OrchardTriple.FiniteRank.Slope
end
end SourceSlopeSpan
section SourceSlopeFactor
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Slope
variable {Site Label σ : Type*}
open Polynomial
variable {atRole : Site → Fin 3 → Label} {m h : Label → ℝ}
    {v : Label → σ → ℝ} {D r : ℕ} {P : Label → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.affine_interp (H : Frame atRole m v D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1) (e : Site) :
    ∃ A B : Polynomial ℝ,
      (∀ t, extValue atRole P (.inr (e,ratio atRole m e t)) = A + C t * B) ∧
      ∀ j, P (atRole e j) = A + C (m (atRole e j)) * B := by
  let B := C (m (atRole e 1) - m (atRole e 0))⁻¹ * (P (atRole e 1) - P (atRole e 0))
  let A := P (atRole e 0) - C (m (atRole e 0)) * B
  have he (t : ℝ) : extValue atRole P (.inr (e,ratio atRole m e t)) = A + C t * B := by
    simp only [extValue,Sum.elim_inr,ratio,Polynomial.smul_eq_C_mul,div_eq_mul_inv,
      map_mul,map_sub,A,B]
    ring
  refine ⟨A,B,he,?_⟩
  intro j
  rw [← he]
  exact Polynomial.ext fun k => by rw [ext_coeff,H.redraw_at (hc k)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.factor_on_span (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r) (hz : ∀ i, (P i).eval (m i) = 0) (e : Site) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ r-1 ∧
      (∀ j, P (atRole e j) = (X - C (m (atRole e j))) * q) ∧
      ∀ t, extValue atRole P (.inr (e,ratio atRole m e t)) = (X - C t) * q := by
  obtain ⟨A,B,hspan,hlabel⟩ := H.affine_interp hc e
  have hA : A + X * B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := H.extend_eval hr hc hd hz e t
    rw [hspan,eval_add,eval_mul,eval_C] at hh
    rwa [eval_add,eval_mul,eval_X,eval_zero]
  have he (t : ℝ) : A + C t * B = (X - C t) * (-B) := by
    rw [eq_neg_of_add_eq_zero_left hA]
    ring
  refine ⟨-B,?_,fun j => (hlabel j).trans (he _),fun t => (hspan t).trans (he t)⟩
  by_cases hn : -B = 0
  · simp [hn]
  have hh := hd (atRole e 0)
  rw [hlabel,he,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hh
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.vanish_high (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r)
    (hz : ∀ i, (P i).eval (m i) = 0)
    (hz' : ∀ i, (P i).derivative.eval (m i) = 0) : P = 0 := by
  funext i
  obtain ⟨e,j,rfl⟩ := H.used i
  obtain ⟨q,_,hlabel,hspan⟩ := H.factor_on_span hr hc hd hz e
  have hq : q = 0 := by
    apply Polynomial.funext
    intro t
    have h := H.extend_deriv hr hc hd hz' e t
    rw [hspan] at h
    simpa only [derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] using h
  rw [hlabel,hq,mul_zero]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Reduced (a : Site → Fin 3 → Label) (m h : Label → ℝ) (v : Label → σ → ℝ)
    (d : ℕ) (target : Label → ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Label → Polynomial ℝ,
    (∀ r ≤ d+1, ∀ j, (fun i => (P r i).coeff j) ∈ evalOn v 1) ∧
    (∀ e, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ j, P (d+1) (a e j) = (X - C (m (a e j))) * q) ∧
    ∀ i x, target i x = ∑ r ∈ range (d+2), piece r (P r i) x (m i * x + h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.reduce (H : Frame atRole m v D) {d : ℕ} (hD : d+1 ≤ D)
    {target : Label → ℝ → ℝ} (hp : Represents m h v d D target) :
    Reduced atRole m h v d target := by
  obtain ⟨P,hd,hc,hz,hz',he⟩ := hp
  refine ⟨P,fun r hr => hc r (hr.trans hD),?_,?_⟩
  · intro e
    obtain ⟨q,hq,hl,_⟩ := H.factor_on_span hD (hc _ hD) (hd _ hD)
      (hz _ hD (Nat.lt_succ_self _)) e
    exact ⟨q,hq,hl⟩
  · intro i x
    rw [he]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hD))
    intro r hr hr'
    have h : r ≤ D := Nat.le_of_lt_succ (mem_range.mp hr)
    have h' : d+1 < r := by rw [mem_range] at hr'; omega
    rw [H.vanish_high h (hc _ h) (hd _ h) (hz _ h (by omega)) (hz' _ h h')]
    simp [piece]
end OrchardTriple.FiniteRank.Slope
end
end SourceSlopeFactor
section SourceMomentDegree
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
variable {Label Site : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {d D : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Spans (v : Label → σ → ℝ) : Prop :=
  ∀ a : σ → ℝ, (∀ i, ∑ j, v i j * a j = 0) → a = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proj_coeff_mem (v : Label → σ → ℝ) (G : σ → Poly) (r k : ℕ) :
    (fun i => (component (proj (v i) G) r).coeff k) ∈ evalOn v 1 := by
  have he : (fun i => (component (proj (v i) G) r).coeff k) =
      ∑ j, (component (G j) r).coeff k • (fun i => v i j) := by
    funext i
    rw [component_coeff_proj,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (evalOn_coord _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_vanish {p : Poly} {m : ℝ} (hd : (dSlope m)^[d+1] p = 0)
    {r : ℕ} (hr : d < r) : (component p r).eval m = 0 := by
  rw [← line_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_degree hd 0).trans_lt hr)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem derivative_vanish {p : Poly} {m : ℝ} (hd : (dSlope m)^[d+1] p = 0)
    {r : ℕ} (hr : d+1 < r) : (component p r).derivative.eval m = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [component_vertical]
    exact eval_vanish (d := d) (by rw [iterate_vertical,hd,map_zero]) (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem represents (G : σ → Poly) (hG : ∀ j, (G j).totalDegree ≤ D)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) :
    Slope.Represents m h v d D (fun i x => value (proj (v i) G) (x,m i*x+h i)) :=
  ⟨fun r i => component (proj (v i) G) r,fun _ _ _ => component_degree _ _,
    fun r _ k => proj_coeff_mem _ _ r k,fun _ _ hr i => eval_vanish (hd i) hr,
    fun _ _ hr i => derivative_vanish (hd i) hr,fun i _ =>
      value_expand ((radial_degree _).trans (degree_proj hG (v i))) _ _⟩
open Slope
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem iterate_mem {T : Type*} {x : T → σ → ℝ} {μ : T → ℝ} (hu : μ ∈ evalOn x 1)
    (G : σ → Poly) (k : ℕ) (s : Fin 2 →₀ ℕ) :
    (fun i => ((dSlope (μ i))^[k] (proj (x i) G)).coeff s) ∈ evalOn x (k+1) := by
  induction k generalizing s with
  | zero =>
    have he : (fun i => (proj (x i) G).coeff s) =
        ∑ j, (G j).coeff s • (fun i => x i j) := by
      funext i
      rw [proj,coeff_sum,Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [coeff_C_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp only [Function.iterate_zero_apply,he]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (evalOn_coord _ _)
  | succ k ih =>
    let P (i : T) := (dSlope (μ i))^[k] (proj (x i) G)
    have hd (j : Fin 2) : (fun i => (pderiv j (P i)).coeff s) ∈ evalOn x (k+1) := by
      have hh := Submodule.smul_mem (evalOn x (k+1)) ((s j : ℝ)+1)
        (ih (s + Finsupp.single j 1))
      simpa only [P,coeff_pderiv,Pi.smul_def,smul_eq_mul,mul_comm] using hh
    simp only [Function.iterate_succ_apply',dSlope,MvPolynomial.coeff_add,coeff_C_mul]
    have hh := evalOn_mul_mem hu (hd 1)
    rw [add_comm 1] at hh
    exact Submodule.add_mem _ (evalOn_mono x (Nat.le_succ _) (hd 0)) hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ext_component (a : Site → Fin 3 → Label) (v : Label → σ → ℝ) (G : σ → Poly)
    (r : ℕ) (z : Expanded Site Label) :
    component (proj (extPoint a v z) G) r =
      extValue a (fun i => component (proj (v i) G) r) z := by
  apply Polynomial.ext
  intro k
  rw [ext_coeff,component_coeff_proj]
  rcases z with i | ⟨e,t⟩
  · exact (component_coeff_proj _ _ _ _).symm
  simp only [ext_inr,component_coeff_proj,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change (v (a e 0) j + t * (v (a e 1) j - v (a e 0) j)) * _ = _
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem vanish_on_span {a : Site → Fin 3 → Label}
    (H : Slope.Frame a m v 2) (hk : d ≤ 1) (G : σ → Poly)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0)
    {r : ℕ} (hr : d+1 < r) :
    (fun i => component (proj (v i) G) r) = 0 := by
  let P (i : Label) := component (proj (v i) G) r
  funext i
  obtain ⟨e,j,rfl⟩ := H.used i
  have he (t : ℝ) : (dSlope t)^[d+1] (proj (extPoint a v
      (.inr (e,ratio a m e t))) G) = 0 := by
    apply MvPolynomial.ext
    intro s
    have hz (i : Label) : ((dSlope (extValue a m (.inl i)))^[d+1]
        (proj (extPoint a v (.inl i)) G)).coeff s = 0 := by
      change ((dSlope (m i))^[d+1] (proj (v i) G)).coeff s = 0
      simp only [hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hh := H.ext_zero (by omega : d+1+1 ≤ 2+1)
      (iterate_mem (ext_mem H.slope) G (d+1) s) hz e (ratio a m e t)
    rw [H.at_slope e t] at hh
    rwa [MvPolynomial.coeff_zero]
  obtain ⟨A,B,hspan,hlabel⟩ := H.affine_interp (P := P) (proj_coeff_mem v G r) e
  have eq (t : ℝ) : component (proj (extPoint a v (.inr (e,ratio a m e t))) G) r =
      A + Polynomial.C t * B := (ext_component ..).trans (hspan t)
  have hA : A + Polynomial.X * B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := eval_vanish (he t) (r := r) (by omega)
    rw [eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hh
    rwa [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
  have hB : B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := derivative_vanish (he t) hr
    rw [eq,eq_neg_of_add_eq_zero_left hA] at hh
    simp only [map_add,map_neg,Polynomial.derivative_mul,Polynomial.derivative_X,
      Polynomial.derivative_C,one_mul,zero_mul,zero_add,Polynomial.eval_add,Polynomial.eval_neg,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] at hh
    rw [Polynomial.eval_zero]
    linarith
  change P (a e j) = 0
  rw [hlabel,eq_neg_of_add_eq_zero_left hA,hB]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_reduction {atRole : Site → Fin 3 → Label}
    (H : Slope.Frame atRole m v 2) (hk : d ≤ 1) (hs : Spans v)
    (G : σ → Poly) (hG : ∀ j, (G j).totalDegree ≤ D)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) :
    ∀ j, (G j).totalDegree ≤ d+1 := by
  intro j
  apply degree_of_components
  intro r hr
  by_cases h : r ≤ D
  · have he := vanish_on_span H hk G hd hr
    apply Polynomial.ext
    intro k
    have hz : (fun l => (component (G l) r).coeff k) = 0 := by
      apply hs
      intro i
      rw [← component_coeff_proj]
      exact (congrArg (fun p : Polynomial ℝ => p.coeff k) (congrFun he i)).trans
        (Polynomial.coeff_zero k)
    rw [Polynomial.coeff_zero]
    exact congrFun hz j
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (((radial_degree _).trans (hG j)).trans_lt (lt_of_not_ge h))
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentDegree
section SourceMomentShift
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def part (ρ : ℝ) (i : Fin 2) (n : ℕ) (p : Poly) : Poly :=
  C ((n+2 : ℕ) : ℝ) * (pderiv i (shell ρ) * p) + shell ρ * pderiv i p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def step (ρ m : ℝ) (n : ℕ) (p : Poly) : Poly :=
  part ρ 0 n p + C m * part ρ 1 n p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shift (ρ m : ℝ) : ℕ → Poly → Poly
  | 0, p => p
  | n+1, p => shift ρ m n (step ρ m n p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem part_spec (ρ : ℝ) (i : Fin 2) (n : ℕ) (p : Poly) :
    pderiv i (shell ρ ^ (n+2) * p) = shell ρ ^ (n+1) * part ρ i n p := by
  rw [pderiv_mul,pderiv_pow,part,map_natCast,show n+2-1 = n+1 by omega,
    pow_succ (shell ρ) (n+1)]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_spec (ρ m : ℝ) (n : ℕ) (p : Poly) :
    dSlope m (shell ρ ^ (n+2) * p) = shell ρ ^ (n+1) * step ρ m n p := by
  rw [dSlope,part_spec,part_spec,step]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_spec (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (dSlope m)^[n] (shell ρ ^ (n+1) * p) = shell ρ * shift ρ m n p := by
  induction n generalizing p with
  | zero => simp [shift]
  | succ n ih => rw [Function.iterate_succ_apply,step_spec,ih,shift]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cut_shell (ρ : ℝ) (p : Poly) :
    (disk ρ).indicator (value (shell ρ * p)) = weighted ρ p := by
  funext z
  by_cases hz : z ∈ disk ρ
  · rw [Set.indicator_of_mem hz,value_mul,value_shell,weighted,weight,max_eq_right
      (le_of_lt (show 0 < ρ^2-z.1^2-z.2^2 from hz))]
  · rw [Set.indicator_of_notMem hz,weighted_off _ hz]

end OrchardTriple.FiniteRank.Moment
end
end SourceMomentShift
end
end
