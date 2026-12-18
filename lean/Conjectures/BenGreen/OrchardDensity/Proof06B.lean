import Conjectures.BenGreen.OrchardDensity.Proof06A

noncomputable section
section
section SourceSweepAvoid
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
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem distant {n t N : ℕ} {p q : Index} (hN : J+1 ≤ N) (hn : t ≤ n)
    (hq : q ∈ box 0 (J*n)) (hp : p ∈ box q t) :
    p ∈ box 0 (N*n) := by
  apply box_mono _ (mem_box_add hp hq)
  exact (le_trans (show t+J*n ≤ (J+1)*n by rw [add_mul,one_mul];omega)
    (Nat.mul_le_mul_right _ hN))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem population_subset {w u : View} {N : ℕ}
    (h : ∀ p ∈ u.nodes B K, p ∈ w.nodes B N ∧ p ∉ badNodes w G B N) :
    u.population G B K ⊆ w.population G B N := by
  intro l hl
  obtain ⟨hl,i,hi,hp,_⟩ := mem_active.mp (mem_population.mp hl)
  obtain ⟨hn,hb⟩ := h i.1 hp
  have he : ¬ B.bad G w.j i.1.val := fun hu => hb (mem_bad.mpr ⟨hn,hu⟩)
  exact mem_population.mpr (mem_active.mpr ⟨hl,i,hi,hn,he⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem included_at {N n t : ℕ} (hJ : J+1 ≤ N) (hn : K*t ≤ n)
    {q : Index} (hq : q ∈ box 0 (J*n))
    (hh : avoids (fun n => badNodes (rootView ν n) G B N) (K*t) n q) :
    (moving η (t,n,q)).population G B K ⊆ (rootView ν n).population G B N := by
  refine population_subset (w := rootView ν n) (u := moving η (t,n,q)) (G := G)
    (B := B) (K := K) (N := N) ?_
  intro p hp
  rw [mem_nodes] at hp ⊢
  simp only [rootView,moving] at hp ⊢
  exact ⟨distant hJ hn hq hp,hh p hp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.includes {N : ℕ} (s : Survey P G U (rootView ν)) (K : ℕ)
    (hJ : J+1 ≤ N) (η : ℕ → ℕ) :
    ∀ᶠ x in typical J, (moving η x).population G B K ⊆ (rootView ν x.2.1).population G B N := by
  refine nearly_typical (J := J) (u := fun x => (moving η x).population G B K ⊆
    (rootView ν x.2.1).population G B N) ?_
  intro t
  refine nearly_imp (avoids_nearly (W := fun n => badNodes (rootView ν n) G B N)
    (s.bad_limit N) J (K*t)) ?_
  filter_upwards [(eventually_ge_atTop (K*t)).filter_mono U_le] with n hn
  exact fun q hq hh => included_at hJ hn hq hh
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepAvoid
section SourceSweepGoodNear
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
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem good_near (s : Survey P G U (rootView ν)) (Z : B.Routing) (hJ : J+1 ≤ A.K)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) (t : ℕ) {e : ℝ} (he : 0 < e) :
    nearly J (fun n q => B.GoodNear D (A.field ν Q n) q t e) := by
  obtain ⟨y,hy,hf⟩ := signal_close A.ρ he
  refine nearly_imp (avoids_nearly (W := fun n => A.lost (rootView ν n))
    (A.lost_limit s Z) J t) ?_
  filter_upwards [hq,s.nearby A.K t hy,(eventually_ge_atTop t).filter_mono U_le] with n hn hf' ht
  intro q hq ha
  have hh (p : B.Node) (hp : p.val ∈ box q t) : p ∈ (rootView ν n).nodes B A.K := by
    rw [mem_nodes]
    simp only [rootView]
    exact distant hJ ht hq hp
  constructor
  · intro p hp hc
    rw [A.field_det hn (hh p hp) hc (ha p hp),norm_zero]
    exact he.le
  intro p u hp hu
  exact A.field_near hn hf p u (hf' p (hh p hp) u (hh u hu) (mem_box_add hp (mem_box_comm.mp hu)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fits (s : Survey P G U (rootView ν)) (Z : B.Routing) (hJ : J+1 ≤ A.K)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) (hr : B.Reproduces D v) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J,
      B.FitsNear D v C (A.field ν Q x.2.1) x.2.2 (K*x.1) e := by
  obtain ⟨M,hM,hm⟩ := A.field_bound hq
  obtain ⟨C,hC,h⟩ := hr M hM
  have ht := h J (fun _ => Set.univ) (A.field ν Q) hm
    (fun t _ he => A.good_near s Z hJ hq t he)
  exact ⟨C,hC,fun e he => nearly_typical (J := J)
    (u := fun x => B.FitsNear D v C (A.field ν Q x.2.1) x.2.2 (K*x.1) e)
    (fun t => ht (K*t) e he)⟩
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepGoodNear
section SourceSweepChoose
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem common_choice {J : ℕ} {E : Type*} [Zero E] (S : E → Prop) (hS : S 0)
    (R : Τ → E → ℝ → Prop)
    (hm : ∀ x a u w, u ≤ w → R x a u → R x a w)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J, ∃ a, S a ∧ R x a e) :
    ∃ a : Τ → E, (∀ x, S (a x)) ∧ ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J, R x (a x) e := by
  let c (n : ℕ) := 1/((n:ℝ)+1)
  let P (x : Τ) (n : ℕ) := ∃ a, S a ∧ R x a (c n)
  let k (x : Τ) := Nat.findGreatest (P x) x.1
  let a := fun x => if ht : P x (k x) then ht.choose else 0
  refine ⟨a,fun x => ?_,fun e he => ?_⟩
  · unfold a
    split
    next ht => exact ht.choose_spec.1
    exact hS
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  filter_upwards [h (c n) (by unfold c;positivity),
    (typical_local J).eventually (eventually_ge_atTop n)] with x hx hxn
  have ha : n ≤ k x := Nat.le_findGreatest (P := P x) hxn hx
  have ht : P x (k x) := Nat.findGreatest_spec (P := P x) hxn hx
  rw [show a x = ht.choose from dif_pos ht]
  apply hm x _ _ _ _ ht.choose_spec.2
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr ha) le_rfl)) hn.le
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fitsAt (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (v : B.Decoration d) (K : ℕ) (x : Τ) (a : Fin d → ℝ) (e : ℝ) :=
  ∀ p : B.Node, p.val ∈ box x.2.2 (K*x.1) → ∀ r : Fin 3, B.live D (B.atRole p r) →
    |A.field ν Q x.2.1 p r - ∑ j, v (B.atRole p r) j * a j| ≤ e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coefficients (s : Survey P G U (rootView ν)) (Z : B.Routing) (hJ : J+1 ≤ A.K)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) (hr : B.Reproduces D v) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ θ : Τ → Fin d → ℝ, (∀ x j, |θ x j| ≤ C) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J, A.fitsAt ν Q v K x (θ x) e := by
  obtain ⟨C,hC,h⟩ := A.fits s Z hJ hq hr K
  exact ⟨C,hC,common_choice (J := J) (fun a : Fin d → ℝ => ∀ j, |a j| ≤ C)
    (fun _ => abs_zero.trans_le hC.le) (A.fitsAt ν Q v K)
    (fun _ _ _ _ he hh p hp r hl => (hh p hp r hl).trans he) h⟩
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepChoose
section SourceSweepMatch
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
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_near {J N K : ℕ} (h : J+1 ≤ N) (ν : ℕ → ℕ) (B : Rooted S) :
    ∀ᶠ x in typical J, ∀ p : B.Node, p.val ∈ box x.2.2 (K*x.1) →
      p ∈ (rootView ν x.2.1).nodes B N := by
  have ht : ∀ᶠ b in nested, K*b.1 ≤ b.2 :=
    eventually_curry_iff.mpr (.of_forall fun t => (eventually_ge_atTop (K*t)).filter_mono U_le)
  filter_upwards [typical_center J,nested_typical J ht] with x hx hn
  intro p hp
  rw [mem_nodes]
  simp only [rootView]
  exact distant h hn hx hp
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fit (s : Survey P G U (rootView ν)) (Z : B.Routing) (hJ : J+1 ≤ A.K)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) (hr : B.Reproduces D v) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ θ : Τ → Fin d → ℝ, (∀ x j, |θ x j| ≤ C) ∧ FlagFit A v ν Q θ J K := by
  obtain ⟨C,hC,θ,hθ,h⟩ := A.coefficients s Z hJ hq hr K
  refine ⟨C,hC,θ,hθ,fun e he => ?_⟩
  obtain ⟨y,hy,hf⟩ := signal_close A.ρ (half_pos he)
  filter_upwards [h _ (half_pos he),(typical_global J).eventually hq,
    (typical_global J).eventually (s.close A.K hy),typical_near (K := K) hJ ν B]
    with x hx hn hh ht
  intro p hp r hl
  have h₀ := hx p hp r hl
  rw [A.field_label hl] at h₀
  let i : Live B D := ⟨B.atRole p r,hl⟩
  have h₁ := hf _ (hn.bounded i) _ _ ((dist_comm _ _).trans_le (hh p (ht p hp)))
  rw [First.dot_apply]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₀).trans_eq (add_halves e))
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepMatch
section SourceFirstQuadratic
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {K : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
open First (col)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one_role_zero {u w : Fin 3 → ℝ} (hu : Function.Injective u)
    (hw : detTest u w = 0) (r : Fin 3) (hz : ∀ t, t ≠ r → w t = 0) : w r = 0 := by
  have hw := congrFun hw 2
  rw [detTest_eq,Pi.zero_apply] at hw
  fin_cases r
  · rw [hz 1 (by decide),hz 2 (by decide),mul_zero,mul_zero,add_zero,add_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
  · rw [hz 0 (by decide),hz 2 (by decide),mul_zero,mul_zero,zero_add,add_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
  · rw [hz 0 (by decide),hz 1 (by decide),mul_zero,mul_zero,zero_add,zero_add] at hw
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def omitRole (r : Fin 3) (g : Live B D → ℝ) (l : Live B D) : ℝ :=
  if B.role l.val = r then 0 else g l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def outside (D : S.Data) (v : B.Decoration d) (r : Fin 3) (l : Live B D) (j : Fin d) : ℝ :=
  omitRole r (col (vec D v) j) l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem omitRole_eq (r : Fin 3) (g : Live B D → ℝ) :
    omitRole r g = g - byRole r g := by
  funext l
  simp only [omitRole,Pi.sub_apply,byRole]
  split <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem outside_mem (P : B.Physical D) (v : B.Decoration d) (r : Fin 3) (j : Fin d) :
    col (outside D v r) j ∈ attributes P v := by
  change omitRole r (col (vec D v) j) ∈ attributes P v
  rw [omitRole_eq]
  exact (attributes P v).sub_mem (coordinate_mem _ _ _) (byRole_mem _ (coordinate_mem _ _ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem outside_spans (P : B.Physical D) (hs : B.Spans D v)
    (hr : B.Redraws D v) (r : Fin 3) :
    Moment.Spans (outside D v r) := by
  intro θ hx
  obtain ⟨Z⟩ := P.good.routing
  have hz (l : B.Carrier) (hl : B.live D l) (h : B.role l ≠ r) : First.dot v θ l = 0 := by
    simpa only [First.dot_apply,outside,omitRole,h,if_false,col,vec] using hx ⟨l,hl⟩
  apply hs
  intro l hl
  rw [← First.dot_apply]
  by_cases h : B.role l = r
  · obtain ⟨p,hp,he⟩ := Z.exists_chosen P.good hl
    rw [h] at he
    rw [← he]
    have hu : Function.Injective (B.slope ∘ B.atRole p) := by
      intro i j hij
      by_contra hn
      exact (abs_pos.mp ((S.patch 0).pos.trans_le (P.blowup.transverse p p hn)))
        (sub_eq_zero.mpr hij)
    have hd : detTest (B.slope ∘ B.atRole p) (First.dot v θ ∘ B.atRole p) = 0 := by
      let f (j : Fin d) (t : Fin 3) := v (B.atRole p t) j
      have hh : First.dot v θ ∘ B.atRole p = ∑ j, θ j • f j := by
        funext t
        simp only [Function.comp_apply,First.dot_apply,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,f,mul_comm]
      rw [hh,map_sum]
      exact sum_eq_zero fun j _ => (map_smul _ _ _).trans (by rw [show
        detTest (B.slope ∘ B.atRole p) (f j) = 0 from hr p hp j,smul_zero])
    exact one_role_zero hu hd r fun t ht => hz _ (P.good.chosen_live hp t)
      (by rw [B.role_at]; exact ht)
  exact hz l hl h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem intensity_omit (hg : P.Geometry) (hv : P.Generic v)
    {g : Live B D → ℝ} (h : g ∈ attributes P v) (r : Fin 3) :
    totalIntensity P (omitRole r g) = ∑ t ∈ univ.erase r, rate P t g := by
  rw [omitRole_eq,(faithful hg hv).sub h (byRole_mem _ h),intensity_byRole,totalIntensity,
    sum_erase_eq_sub (mem_univ _)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_sum (hg : P.Geometry) (hv : P.Generic v) (r : Fin 3)
    {ι : Type*} (I : Finset ι) (f : ι → Live B D → ℝ)
    (hf : ∀ i ∈ I, f i ∈ attributes P v) :
    rate P r (∑ i ∈ I, f i) = ∑ i ∈ I, rate P r (f i) := by
  have he : byRole r (∑ i ∈ I, f i) = ∑ i ∈ I, byRole r (f i) := by
    funext l
    by_cases h : B.role l.val = r <;> simp [byRole,Finset.sum_apply,h]
  rw [← intensity_byRole,he,(faithful hg hv).sum _ _ (fun i hi => byRole_mem r (hf i hi))]
  simp only [intensity_byRole]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_sum {Label : Type*} (x : Label → Fin d → ℝ)
    (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    First.dot x (∑ j, a j • b j) = ∑ j, a j • First.dot x (b j) := by
  funext l
  simp only [First.dot_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem solve_recover {M : Fin d → Fin d → ℝ} (hp : Moment.Positive M)
    (θ x : Fin d → ℝ) (hx : ∀ j, x j = ∑ k, M j k * θ k) :
    θ = ∑ j, x j • First.solve hp (Pi.single j 1) := by
  have he : x = First.action M θ := funext hx
  have hd : (∑ j, x j • Pi.single j (1:ℝ)) = x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  simp_rw [← map_smul]
  rw [← map_sum,hd,he]
  exact ((LinearEquiv.ofBijective (First.action M) (First.action_bijective hp)).symm_apply_apply θ).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reconstruction (hg : P.Geometry) (hv : P.Generic v)
    (hs : B.Spans D v) (hr : B.Redraws D v) (r : Fin 3) :
    ∃ f : Fin d → Live B D → ℝ, (∀ j, f j ∈ attributes P v) ∧
      ∀ θ : Fin d → ℝ, First.dot (vec D v) θ =
        ∑ j : Fin d, (∑ t ∈ univ.erase r,
          rate P t (col (vec D v) j * First.dot (vec D v) θ)) • f j := by
  let V := vec D v
  let W := outside D v r
  have hc : ∀ j, col V j ∈ attributes P v := coordinate_mem _ _
  have hw : ∀ j, col W j ∈ attributes P v := outside_mem _ _ _
  have hp := (faithful hg hv).positive hw (outside_spans P hs hr r)
  let b (j : Fin d) := First.solve hp (Pi.single j 1)
  refine ⟨fun j => First.dot V (b j),fun j => First.dot_mem hc _,fun θ => ?_⟩
  let x (j : Fin d) := ∑ t ∈ univ.erase r, rate P t (col V j * First.dot V θ)
  have he (j : Fin d) : x j = ∑ k, First.gram (totalIntensity P) W j k * θ k := by
    have hu : omitRole r (col V j * First.dot V θ) = col W j * First.dot W θ := by
      funext l
      by_cases hl : B.role l.val = r <;>
        simp [First.dot_apply,col,W,V,outside,omitRole,hl]
    unfold x
    rw [← intensity_omit hg hv ((attributes P v).mul_mem (hc j) (First.dot_mem hc θ)) r,hu]
    exact (faithful hg hv).expand hw (hw j) θ
  exact (congrArg (First.dot V) (solve_recover hp θ x he)).trans (dot_sum V x b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quadratic_identity (hg : P.Geometry) (hv : P.Generic v)
    (hs : B.Spans D v) (hr : B.Redraws D v) :
    ∃ f : Fin 3 → Fin d → Live B D → ℝ, (∀ r j, f r j ∈ attributes P v) ∧
      ∀ θ : Fin d → ℝ, totalIntensity P ((First.dot (vec D v) θ)^2) =
        ∑ r : Fin 3, ∑ t ∈ univ.erase r, ∑ j : Fin d,
          rate P r (f r j * First.dot (vec D v) θ) *
          rate P t (col (vec D v) j * First.dot (vec D v) θ) := by
  choose f hf he using reconstruction hg hv hs hr
  refine ⟨f,hf,fun θ => ?_⟩
  let u := First.dot (vec D v) θ
  have hu : u ∈ attributes P v := First.dot_mem (coordinate_mem _ _) θ
  unfold totalIntensity
  refine sum_congr rfl fun r _ => ?_
  let x (j : Fin d) := ∑ t ∈ univ.erase r, rate P t (col (vec D v) j * u)
  have hx : u^2 = ∑ j, x j • (f r j * u) := by
    rw [sq]
    conv_lhs => lhs; rw [show u = ∑ j, x j • f r j from he r θ]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => smul_mul_assoc _ _ _
  rw [hx,rate_sum hg hv _ _ _ (fun j _ =>
    (attributes P v).smul_mem ((attributes P v).mul_mem (hf r j) hu) _)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [rate_smul hg hv r ((attributes P v).mul_mem (hf r j) hu),mul_comm]
  exact mul_sum _ _ _
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstQuadratic
section SourceFirstCross
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {K : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem live_separation {l j : Live B D} (h : B.role l.val ≠ B.role j.val) :
    a ≤ |slope B D l - slope B D j| := by
  have he := B.cross (i := B.rep l.val) (j := B.rep j.val) h
  rw [B.carrier_rep,B.carrier_rep] at he
  exact he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem group_separation {I : Finset (Live B D)} (hr : r ≠ t)
    {l j : Live B D} (hl : l ∈ group I r) (hj : j ∈ group I t) :
    a ≤ |slope B D l - slope B D j| :=
  live_separation (by rw [(mem_group.mp hl).2,(mem_group.mp hj).2]; exact hr)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairPoint (w : View) (P : B.Physical D) (l j : Live B D) : Pt :=
  Transverse.hit (slope B D l) (w.height P l) (slope B D j) (w.height P j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairPoint_eq (w : View) (P : B.Physical D) {l j : Live B D}
    (h : B.role l.val ≠ B.role j.val) :
    pairPoint w P l j = P.scaledHit w.q w.R l.val j.val := by
  have hne : B.slope l.val - B.slope j.val ≠ 0 :=
    abs_pos.mp ((S.patch 0).pos.trans_le (live_separation h))
  simp only [pairPoint,Transverse.hit,View.height,View.off,slope,Physical.scaledHit,
    Physical.scaledOffset,Physical.hit]
  apply Prod.ext
  · dsimp
    field_simp
    ring
  dsimp
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairSum (w : View) (P : B.Physical D) (I : Finset (Live B D)) (r t : Fin 3)
    (g g' : Live B D → ℝ) (φ : Pt → ℝ) (Q : Live B D → Polynomial ℝ) : ℝ :=
  (∑ j ∈ group I t, ∑ l ∈ group I r,
    g l * g' j * φ (pairPoint w P l j) *
      (Q l).eval (pairPoint w P l j).1 * (Q j).eval (pairPoint w P l j).1 /
      |slope B D l - slope B D j|) / (w.R:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairSum_one (w : View) (P : B.Physical D) (I : Finset (Live B D)) (r t : Fin 3)
    (g g' : Live B D → ℝ) (φ : Pt → ℝ) :
    pairSum w P I r t g g' φ 1 =
      (∑ j ∈ group I t, ∑ l ∈ group I r,
        g l * g' j * φ (pairPoint w P l j) / |slope B D l - slope B D j|) / (w.R:ℝ)^2 := by
  simp [pairSum]
open Transverse (Control Weak Fits entry pair_uniform_core product_limit)
variable {I : ι → Finset (Live B D)} {φ : Pt → ℝ} {M : ℝ} {Ω : Set Pt}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.pair_general (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (hi : ∀ i, I i ⊆ (Y i).population G B K)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hm : 0 ≤ M) (hM : Fits Ω M) (hφ : Continuous φ) (hs : ∀ z ∉ Ω, φ z = 0)
    (hw : ∀ ψ : Pt → ℝ, Continuous ψ → (∀ z ∉ Ω, ψ z = 0) →
      Tendsto (fun i => (∑ l ∈ group (I i) r, g l *
        along ψ (slope B D l) ((Y i).height P l)) / (Y i).R) F (𝓝 (rate P r g * ∫ z, ψ z)))
    (hw' : Tendsto (fun i => (∑ j ∈ group (I i) t, g' j *
        along φ (slope B D j) ((Y i).height P j)) / (Y i).R)
      F (𝓝 (rate P t g' * ∫ z, φ z))) :
    Tendsto (fun i => pairSum (Y i) P (I i) r t g g' φ 1)
      F (𝓝 (rate P r g * rate P t g' * ∫ z, φ z)) := by
  obtain ⟨C,hC,hL,hg₀,hb⟩ := s.population_bounds Z K hv hg hg'
  let J (u : Fin 3) (i : ι) := group (I i) u
  let R (i : ι) := (Y i).R
  let Q (_ : ι) (_ : Live B D) := (1 : Polynomial ℝ)
  let H (i : ι) := (Y i).height P
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hsub (u : Fin 3) (i : ι) : J u i ⊆ (Y i).population G B K :=
    (filter_subset _ _).trans (hi i)
  have hc₁ : ∀ᶠ i in F, Control C (J r i) (R i) g (slope B D) (Q i) := by
    filter_upwards [s.pos,hb] with i hr' hb'
    exact ⟨hr',(Nat.cast_le.mpr (card_le_card (hsub r i))).trans hb'.1,
      fun l _ => ⟨(B.slope_bound _).trans hL,(hg₀ _).1,Transverse.Bounded.one hC⟩⟩
  have hc₂ : ∀ᶠ i in F, 0 < R i ∧ ((J t i).card:ℝ) ≤ C*R i ∧
      ∀ j ∈ J t i, |g' j| ≤ C := by
    filter_upwards [s.pos,hb] with i hr' hb'
    exact ⟨hr',(Nat.cast_le.mpr (card_le_card (hsub t i))).trans hb'.1,fun j _ => (hg₀ j).2⟩
  have he : Weak F Ω (rate P r g) (Transverse.average (J r) R g (slope B D) H Q) := by
    intro ψ hψ hψ'
    simpa only [Transverse.average,Q,Transverse.alongQ_one] using hw ψ hψ hψ'
  let W (i : ι) (l j : Live B D) :=
    g l * φ (pairPoint (Y i) P l j) / |slope B D l - slope B D j|
  let T (i : ι) (j : Live B D) := rate P r g * along φ (slope B D j) (H i j)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ j ∈ J t i,
      |(∑ l ∈ J r i, W i l j) / (R i:ℝ) - T i j| ≤ ε := by
    intro ε hε
    filter_upwards [pair_uniform_core hC (S.patch 0).pos hm hM hc₁ he hφ hs ε hε,hb]
      with i hu hb'
    intro j hj
    have hu' := hu (slope B D j) (H i j) ((B.slope_bound _).trans hL)
      (hb'.2 _ (hsub t i hj)) (fun l hl => group_separation hr hl hj) 1
      (Transverse.Bounded.one hC)
    simpa only [W,T,Q,pairPoint,entry,Transverse.multiply_one,mul_div_assoc] using hu'
  have hy : Tendsto (fun i => (∑ j ∈ J t i, g' j * T i j) / (R i:ℝ)) F
      (𝓝 (rate P r g * rate P t g' * ∫ z, φ z)) := by
    have ht := hw'.const_mul (rate P r g)
    rw [← mul_assoc] at ht
    simpa only [T,mul_left_comm (g' _) (rate P r g),← mul_sum,mul_div_assoc] using ht
  have hp := product_limit hc hc₂ W T hu hy
  refine hp.congr' (.of_forall fun i => ?_)
  dsimp only [J,R]
  rw [pairSum_one]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  unfold W
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.population_pair (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hφ : Continuous φ) (hs : Off φ M) (hK : aperture P.A M ≤ K) :
    Tendsto (fun i => pairSum (Y i) P ((Y i).population G B K) r t g g' φ 1)
      F (𝓝 (rate P r g * rate P t g' * ∫ z, φ z)) := by
  have hh : Fits {z | ‖z‖ < M} (|M|+1) :=
    fun z hz => (Transverse.fits_ball M z hz).trans_le ((le_abs_self M).trans
      (le_add_of_nonneg_right zero_le_one))
  exact s.pair_general Z hv (fun _ => Subset.refl _) hg hg' hr (by positivity) hh hφ
    (fun z hz => hs _ (le_of_not_gt hz))
    (fun _ hψ hψ' => s.population_line Z hv r hg hψ ((Transverse.fits_ball M).off hψ') hK)
    (s.population_line Z hv t hg' hφ hs hK)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Cut.window_pair (A : Cut P G) (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hφ : Continuous φ) (hs : ∀ z ∉ Moment.disk A.ρ, φ z = 0) :
    Tendsto (fun i => pairSum (Y i) P (A.window (Y i)) r t g g' φ 1)
      F (𝓝 (rate P r g * rate P t g' * ∫ z, φ z)) := by
  exact s.pair_general Z hv (fun i => A.window_subset (Y i)) hg hg' hr (by norm_num)
    A.fits_disk hφ hs (fun _ hψ hψ' => A.window_line s Z hv r hg hψ hψ')
      (A.window_line s Z hv t hg' hφ hs)
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstCross
section SourceFirstPair
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {K : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
namespace Cut
variable (A : Cut P G) {φ : Pt → ℝ}
variable {Y : ℕ → View} {ε : ℝ} {k : ℕ} {Q : ℕ → Live B D → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_pair (s : Survey P G U Y) (Z : B.Routing) (hY : ∀ i, (Y i).R = i)
    (hv : P.Generic v) (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hz : A.Vanishes Y v Q) {I : ℕ → Finset (Live B D)}
    (hi : ∀ i, A.window (Y i) ⊆ I i) (hi' : ∀ i, I i ⊆ (Y i).population G B A.K)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hφ : Continuous φ) (hs : ∀ z ∉ Moment.disk A.ρ, φ z = 0) :
    Tendsto (fun n => pairSum (Y n) P (I n) r t g g' φ (Q n)) U (𝓝 0) := by
  obtain ⟨C,hC,hL,hg₀,hb⟩ := s.population_bounds Z A.K hv hg hg'
  have hsub (u : Fin 3) (i : ℕ) : group (I i) u ⊆ (Y i).population G B A.K :=
    (filter_subset _ _).trans (hi' i)
  apply Transverse.pair_product_weighted (I := fun n => group (I n) r)
    (J := fun n => group (I n) t) (R := fun n => (Y n).R) (m := slope B D) (m' := slope B D)
    (g := g) (g' := g') (h := fun n => (Y n).height P) (h' := fun n => (Y n).height P)
    (Q := Q) (Q' := Q) hC (S.patch 0).pos _ _ _ (A.group_moment hY hq hz r hg hi) hφ hs
  · filter_upwards [s.pos,hb,hq] with n hn hb' hq'
    exact ⟨hn,(Nat.cast_le.mpr (card_le_card (hsub r n))).trans hb'.1,fun l _ =>
      ⟨(B.slope_bound _).trans hL,(hg₀ _).1,(hq'.bounded _).mono hC⟩⟩
  · filter_upwards [hb,hq] with n hb' hq'
    exact ⟨(Nat.cast_le.mpr (card_le_card (hsub t n))).trans hb'.1,fun j hj =>
      ⟨(B.slope_bound _).trans hL,(hg₀ _).2,hb'.2 _ (hsub t n hj),(hq'.bounded _).mono hC⟩⟩
  exact .of_forall fun _ _ hl _ hj => group_separation hr hl hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem window_pair_weighted (s : Survey P G U Y) (Z : B.Routing) (hY : ∀ i, (Y i).R = i)
    (hv : P.Generic v) (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hz : A.Vanishes Y v Q) (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v)
    (hr : r ≠ t) (hφ : Continuous φ) (hs : ∀ z ∉ Moment.disk A.ρ, φ z = 0) :
    Tendsto (fun n => pairSum (Y n) P (A.window (Y n)) r t g g' φ (Q n)) U (𝓝 0) :=
  A.weighted_pair s Z hY hv hq hz (fun _ => Subset.refl _)
    (fun n => A.window_subset (Y n)) hg hg' hr hφ hs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem population_pair_weighted (s : Survey P G U Y) (Z : B.Routing) (hY : ∀ i, (Y i).R = i)
    (hv : P.Generic v) (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hz : A.Vanishes Y v Q) (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v)
    (hr : r ≠ t) (hφ : Continuous φ) (hs : ∀ z ∉ Moment.disk A.ρ, φ z = 0) :
    Tendsto (fun n => pairSum (Y n) P ((Y n).population G B A.K) r t g g' φ (Q n)) U
      (𝓝 0) :=
  A.weighted_pair s Z hY hv hq hz (fun n => A.window_subset (Y n))
    (fun _ => Subset.refl _) hg hg' hr hφ hs
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstPair
section SourcePairData
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Ordered (B : Rooted S) (D : S.Data) := Live B D × Live B D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairSet (I : Finset (Live B D)) (r t : Fin 3) : Finset (Ordered B D) :=
  group I t ×ˢ group I r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairLoc (P : B.Physical D) (p : Ordered B D) : Index := P.assign p.2.val p.1.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairRank (w : View) (P : B.Physical D) (p : Ordered B D) : Pt :=
  P.scaledRank w.q w.R (pairLoc P p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairBase (p : Ordered B D) : ℝ := 1 / |slope B D p.2 - slope B D p.1|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairValue (g g' : Live B D → ℝ) (H H' : ℕ → Live B D → Live B D → ℝ)
    (n : ℕ) (p : Ordered B D) : ℝ :=
  g p.2 * g' p.1 * H n p.2 p.1 * H' n p.2 p.1 / |slope B D p.2 - slope B D p.1|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairMean (P : B.Physical D) (v : B.Decoration d) (θ : Τ → Fin d → ℝ)
    (r t : Fin 3) (g g' : Live B D → ℝ) (x : Τ) : ℝ :=
  rate P r (g * First.dot (vec D v) (θ x)) * rate P t (g' * First.dot (vec D v) (θ x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def largePairs (ν : ℕ → ℕ) (G : Schedule D.tests) (B : Rooted S)
    (N : ℕ) (r t : Fin 3) (n : ℕ) : Finset (Ordered B D) :=
  pairSet ((rootView ν n).population G B N) r t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def localPairs (η : ℕ → ℕ) (G : Schedule D.tests) (B : Rooted S)
    (K : ℕ) (r t : Fin 3) (x : Τ) : Finset (Ordered B D) :=
  pairSet ((moving η x).population G B K) r t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def assignedSum (w : View) (P : B.Physical D) (I : Finset (Live B D)) (r t : Fin 3)
    (g g' : Live B D → ℝ) (φ : Pt → ℝ) : ℝ :=
  (∑ p ∈ pairSet I r t, φ (pairRank w P p) * (g p.2 * g' p.1) * pairBase p) / (w.R:ℝ)^2
variable {I I' : Finset (Live B D)} {p : Ordered B D}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_pairSet :
    p ∈ pairSet I r t ↔ p.1 ∈ group I t ∧ p.2 ∈ group I r := mem_product
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_diff (hrt : r ≠ t) (hp : p ∈ pairSet I r t) :
    B.role p.2.val ≠ B.role p.1.val := by
  obtain ⟨hj,hl⟩ := mem_pairSet.mp hp
  rw [(mem_group.mp hl).2,(mem_group.mp hj).2]
  exact hrt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairSet_mono (hi : I ⊆ I') (r t : Fin 3) : pairSet I r t ⊆ pairSet I' r t :=
  fun _ hp => mem_pairSet.mpr
    ⟨group_mono hi _ (mem_pairSet.mp hp).1,group_mono hi _ (mem_pairSet.mp hp).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairBase_nonneg (p : Ordered B D) : 0 ≤ pairBase p := by
  unfold pairBase
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairBase_le (hrt : r ≠ t) (hp : p ∈ pairSet I r t) : pairBase p ≤ 1/a :=
  one_div_le_one_div_of_le (S.patch 0).pos (live_separation (pair_diff hrt hp))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairSet_card (I : Finset (Live B D)) (r t : Fin 3) :
    (pairSet I r t).card ≤ I.card^2 := by
  rw [pairSet,card_product,sq]
  exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.assigned_close (s : Survey P G F Y) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
      (‖pairPoint (Y i) P l j‖ ≤ M ∨ ‖pairRank (Y i) P (j,l)‖ ≤ M) →
      dist (pairPoint (Y i) P l j) (pairRank (Y i) P (j,l)) ≤ ε := by
  let R := max (aperture P.A M) ⌈2*M⌉₊
  filter_upwards [s.accurate R ε he,s.pos] with i hi hr
  intro l j h hu
  rw [pairPoint_eq _ _ h] at hu ⊢
  rw [dist_eq_norm]
  apply (norm_le_l1 _).trans
  apply hi.pair l.val j.val h
  rcases hu with hu|hu
  · right
    exact (l1_le_norm _).trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))))
  left
  exact box_mono (Nat.mul_le_mul_right _ (le_max_left _ _)) (scaledRank_le hr hu)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.assigned_error (s : Survey P G F Y)
    (hc : Continuous φ) (hs : Off φ M) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
      |φ (pairRank (Y i) P (j,l)) - φ (pairPoint (Y i) P l j)| ≤ ε := by
  obtain ⟨u,hu,hu'⟩ := Metric.uniformContinuous_iff.mp
    (hs.compact.uniformContinuous_of_continuous hc) ε he
  filter_upwards [s.assigned_close M (half_pos hu)] with i hi
  intro l j h
  by_cases hh : ‖pairPoint (Y i) P l j‖ ≤ M ∨ ‖pairRank (Y i) P (j,l)‖ ≤ M
  · rw [← Real.dist_eq,dist_comm]
    exact (hu' ((hi _ _ h hh).trans_lt (half_lt_self hu))).le
  push Not at hh
  rw [hs _ hh.2.le,hs _ hh.1.le,sub_self,abs_zero]
  exact he.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_mass_le {R : ℕ} (hI : (I.card:ℝ) ≤ C*R) (hrt : r ≠ t) :
    ∑ p ∈ pairSet I r t, pairBase p ≤ (C^2/a) * (R:ℝ)^2 := by
  apply (sum_le_card_nsmul _ _ _ (fun _ hp => pairBase_le hrt hp)).trans
  rw [nsmul_eq_mul]
  have hc : ((pairSet I r t).card:ℝ) ≤ (C*R)^2 :=
    (Nat.cast_le.mpr (pairSet_card I r t)).trans (by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI _)
  exact (mul_le_mul_of_nonneg_right hc (one_div_nonneg.mpr (S.patch 0).pos.le)).trans_eq
    (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_error {R : ℕ} (hR : 0 < R) (hI : (I.card:ℝ) ≤ C*R) (hrt : r ≠ t)
    {f u : Ordered B D → ℝ} (he : 0 ≤ ε)
    (hu : ∀ p ∈ pairSet I r t, |f p - u p| ≤ ε * pairBase p) :
    |(∑ p ∈ pairSet I r t, f p) / (R:ℝ)^2 - (∑ p ∈ pairSet I r t, u p) / (R:ℝ)^2| ≤
      C^2 / a * ε := by
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (R:ℝ)),div_le_iff₀ (by positivity : 0 < (R:ℝ)^2),
    ← sum_sub_distrib]
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hu)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (pair_mass_le hI hrt) he).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairSum_flat (w : View) (P : B.Physical D) (I : Finset (Live B D)) (r t : Fin 3)
    (g g' : Live B D → ℝ) (φ : Pt → ℝ) :
    pairSum w P I r t g g' φ 1 =
      (∑ p ∈ pairSet I r t,
        φ (pairPoint w P p.2 p.1) * (g p.2 * g' p.1) * pairBase p) / (w.R:ℝ)^2 := by
  rw [pairSum_one,pairSet,sum_product]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  dsimp only [pairBase]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.assigned_pair (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hφ : Continuous φ) (hs : Off φ M) (hK : aperture P.A M ≤ K) :
    Tendsto (fun i => assignedSum (Y i) P ((Y i).population G B K) r t g g' φ)
      F (𝓝 (rate P r g * rate P t g' * ∫ z, φ z)) := by
  obtain ⟨C,hC,_,hb,hc⟩ := s.population_bounds Z K hv hg hg'
  have hc' : 0 ≤ C := zero_le_one.trans hC
  refine close_limit (s.population_pair Z hv hg hg' hr hφ hs hK) (C^2/a*C^2) fun ε he => ?_
  filter_upwards [s.assigned_error hφ hs he,s.pos,hc] with i hi hR hI
  rw [assignedSum,pairSum_flat,mul_assoc (C^2/a)]
  apply pair_error hR hI.1 hr (by positivity)
  intro p hp
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pairBase_nonneg p)]
  apply mul_le_mul_of_nonneg_right _ (pairBase_nonneg p)
  rw [mul_comm (C^2),sq]
  exact mul_le_mul (hi _ _ (pair_diff hr hp))
    (mul_le_mul (hb _).1 (hb _).2 (abs_nonneg _) hc') (by positivity) he.le
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairData
section SourcePairMass
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem largeSum_base (P : B.Physical D) (G : Schedule D.tests) (ν : ℕ → ℕ)
    (N : ℕ) (r t : Fin 3) (n : ℕ) :
    largeSum P (pairLoc P) (largePairs ν G B N r t) (fun _ => pairBase) n =
      assignedSum (rootView ν n) P ((rootView ν n).population G B N) r t 1 1 cutoff := by
  simp only [largeSum,largePairs,assignedSum,Pi.one_apply,mul_one]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem localSum_base (P : B.Physical D) (G : Schedule D.tests) (η : ℕ → ℕ)
    (K : ℕ) (r t : Fin 3) (x : Τ) :
    localSum P (pairLoc P) (localPairs η G B K r t) (fun _ => pairBase) x =
      assignedSum (moving η x) P ((moving η x).population G B K) r t 1 1 kernel := by
  simp only [localSum,localPairs,assignedSum,Pi.one_apply,mul_one]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_mass (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hN : aperture P.A 4 ≤ N) (hK : aperture P.A 1 ≤ K)
    (hi : ∀ᶠ x in typical J, (moving η x).population G B K ⊆
      (rootView ν x.2.1).population G B N) (hr : r ≠ t) :
    Mass P J (pairLoc P) (largePairs ν G B N r t) (localPairs η G B K r t)
      pairBase (rate P r 1 * rate P t 1) := by
  have ho : (1 : Live B D → ℝ) ∈ attributes P v := (attributes P v).one_mem
  refine ⟨.of_forall fun _ p _ => pairBase_nonneg p,?_,
    hi.mono (fun _ h => pairSet_mono h r t),?_,?_⟩
  · obtain ⟨C,hC,_,_,hb⟩ := s.population_bounds Z N hv ho ho
    have hc : 0 < C := zero_lt_one.trans_le hC
    refine ⟨C^2/a,div_pos (by positivity) (S.patch 0).pos,?_⟩
    filter_upwards [hb] with n hn
    exact pair_mass_le hn.1 hr
  · simp_rw [funext (largeSum_base P G ν N r t)]
    exact s.assigned_pair Z hv ho ho hr continuous_cutoff off_cutoff hN
  simp_rw [funext (localSum_base P G η K r t)]
  exact u.assigned_pair Z hv ho ho hr continuous_kernel off_kernel hK
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def componentAttr (D : S.Data) (v : B.Decoration d) (g : Live B D → ℝ) (j : Fin d) :=
  g * First.col (vec D v) j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem componentAttr_mem (hg : g ∈ attributes P v) (j : Fin d) :
    componentAttr D v g j ∈ attributes P v :=
  (attributes P v).mul_mem hg (coordinate_mem _ _ j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_dot (hp : P.Geometry) (hv : P.Generic v)
    (hg : g ∈ attributes P v) (r : Fin 3) (x : Fin d → ℝ) :
    rate P r (g * First.dot (vec D v) x) =
      ∑ j, x j * rate P r (componentAttr D v g j) := by
  simp only [First.dot,mul_sum,mul_smul_comm]
  change rate P r (∑ j, x j • componentAttr D v g j) = _
  rw [rate_sum hp hv r univ (fun j => x j • componentAttr D v g j)
    (fun j _ => (attributes P v).smul_mem (componentAttr_mem hg j) _)]
  exact sum_congr rfl fun j _ => rate_smul hp hv r (componentAttr_mem hg j) (x j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assignedSum_left (w : View) (P : B.Physical D) (I : Finset (Live B D))
    (r t : Fin 3) (g g' : Live B D → ℝ) (φ : Pt → ℝ)
    (v : B.Decoration d) (x : Fin d → ℝ) :
    assignedSum w P I r t (g * First.dot (vec D v) x) g' φ =
      ∑ j, x j * assignedSum w P I r t (componentAttr D v g j) g' φ := by
  simp only [assignedSum,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.mul_apply,First.dot_apply,mul_sum,sum_mul,componentAttr,First.col]
  exact sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assignedSum_right (w : View) (P : B.Physical D) (I : Finset (Live B D))
    (r t : Fin 3) (g g' : Live B D → ℝ) (φ : Pt → ℝ)
    (v : B.Decoration d) (x : Fin d → ℝ) :
    assignedSum w P I r t g (g' * First.dot (vec D v) x) φ =
      ∑ j, x j * assignedSum w P I r t g (componentAttr D v g' j) φ := by
  simp only [assignedSum,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.mul_apply,First.dot_apply,mul_sum,sum_mul,componentAttr,First.col]
  exact sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_dot_bound (hp : P.Geometry) (hv : P.Generic v) (hg : g ∈ attributes P v)
    (r : Fin 3) (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ x, |rate P r (g * First.dot (vec D v) (θ x))| ≤ B₀ := by
  let f (j : Fin d) := C * |rate P r (componentAttr D v g j)|
  have hn : ∀ j, 0 ≤ f j := fun j => mul_nonneg hc (abs_nonneg _)
  have he : 0 ≤ ∑ j, f j := sum_nonneg fun j _ => hn j
  refine ⟨(∑ j, f j)+1,by positivity,fun x => ?_⟩
  rw [rate_dot hp hv hg]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ x j) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairMean_bound (hp : P.Geometry) (hv : P.Generic v) (hg : g ∈ attributes P v)
    (hg' : g' ∈ attributes P v) (r t : Fin 3) (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ x, |pairMean P v θ r t g g' x| ≤ B₀ := by
  obtain ⟨R,hR,hr⟩ := rate_dot_bound hp hv hg r hc hθ
  obtain ⟨T,hT,ht⟩ := rate_dot_bound hp hv hg' t hc hθ
  refine ⟨R*T,mul_pos hR hT,fun x => ?_⟩
  rw [pairMean,abs_mul]
  exact mul_le_mul (hr x) (ht x) (abs_nonneg _) hR.le
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairMass
section SourcePairApprox
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def PairClose (P : B.Physical D) (G : Schedule D.tests) (η : ℕ → ℕ) (K J : ℕ)
    (v : B.Decoration d) (θ : Τ → Fin d → ℝ)
    (H H' : ℕ → Live B D → Live B D → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J,
    ∀ l ∈ (moving η x).population G B K, ∀ j ∈ (moving η x).population G B K,
      B.role l.val ≠ B.role j.val → micro P x (P.assign l.val j.val) ≠ 0 →
        |H x.2.1 l j - First.dot (vec D v) (θ x) l| ≤ ε ∧
        |H' x.2.1 l j - First.dot (vec D v) (θ x) j| ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_variable_sum (_hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C)
    (u : Fin d → Τ → ℝ) (hu : ∀ j, Tendsto (u j) (typical J) (𝓝 0)) :
    Tendsto (fun x => ∑ j, θ x j * u j x) (typical J) (𝓝 0) := by
  have hh (j : Fin d) : Tendsto (fun x => θ x j * u j x) (typical J) (𝓝 0) := by
    have hm := (hu j).abs.const_mul C
    rw [abs_zero,mul_zero] at hm
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _) (fun x => ?_) hm
    dsimp only [Function.comp_apply]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ x j) (abs_nonneg _)
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j _ => hh j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assignedSum_expand (hp : P.Geometry) (hv : P.Generic v)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v)
    (w : View) (I : Finset (Live B D)) (r t : Fin 3)
    (θ : Τ → Fin d → ℝ) (x : Τ) :
    assignedSum w P I r t (g * First.dot (vec D v) (θ x))
      (g' * First.dot (vec D v) (θ x)) kernel -
      pairMean P v θ r t g g' x * (∫ z, kernel z) =
    ∑ i, θ x i * ∑ j, θ x j *
      (assignedSum w P I r t (componentAttr D v g i) (componentAttr D v g' j) kernel -
       rate P r (componentAttr D v g i) * rate P t (componentAttr D v g' j) *
        (∫ z, kernel z)) := by
  rw [pairMean,rate_dot hp hv hg,rate_dot hp hv hg',assignedSum_left,
    sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [assignedSum_right]
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assigned_variable (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hK : aperture P.A 1 ≤ K)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C) :
    Tendsto (fun x => assignedSum (moving η x) P ((moving η x).population G B K) r t
      (g * First.dot (vec D v) (θ x)) (g' * First.dot (vec D v) (θ x)) kernel -
      pairMean P v θ r t g g' x * (∫ z, kernel z)) (typical J) (𝓝 0) := by
  simp_rw [assignedSum_expand u.geo hv hg hg']
  apply pair_variable_sum hc hθ
  intro i
  apply pair_variable_sum hc hθ
  intro j
  have ht := u.assigned_pair Z hv (componentAttr_mem hg i) (componentAttr_mem hg' j)
    hr continuous_kernel off_kernel hK
  simpa only [sub_self] using ht.sub_const
    (rate P r (componentAttr D v g i) * rate P t (componentAttr D v g' j) * (∫ z, kernel z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_bound (hv : P.Generic v) (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ x l, |First.dot (vec D v) (θ x) l| ≤ B₀ := by
  obtain ⟨T,hT,ht⟩ := hv.bounded
  refine ⟨d*(T*C)+1,by positivity,fun x l => ?_⟩
  rw [First.dot_apply]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (T*C) ?_) (by simp)
  intro j _
  rw [abs_mul]
  exact mul_le_mul (ht _ _) (hθ _ _) (abs_nonneg _) hT.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_term_bound {T U c a b x y u v s : ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hs : 0 ≤ s)
    (hm : |c| ≤ M) (ha : |a| ≤ C) (hb : |b| ≤ C) (hy : |y| ≤ T) (hu : |u| ≤ U)
    (h : c ≠ 0 → |x - u| ≤ ε ∧ |y - v| ≤ ε) :
    |c * (a*b*x*y*s) - c * (a*u*(b*v)) * s| ≤ M*C^2*(T+U)*ε*s := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hm
  have hT : 0 ≤ T := (abs_nonneg _).trans hy
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  by_cases hz : c = 0
  · rw [hz,zero_mul,zero_mul,zero_mul,sub_self,abs_zero]
    positivity
  obtain ⟨hx,hv⟩ := h hz
  have hh : |x*y-u*v| ≤ (T+U)*ε := by
    rw [show x*y-u*v = y*(x-u) + u*(y-v) by ring,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hy hx (abs_nonneg _) hT)
      (mul_le_mul hu hv (abs_nonneg _) hU)
  rw [show c*(a*b*x*y*s) - c*(a*u*(b*v))*s = c*(a*b)*(x*y-u*v)*s by ring,
    abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hs,sq,mul_assoc (M*(C*C))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hm (mul_le_mul ha hb (abs_nonneg _) hc) (by positivity) hM) hh
      (abs_nonneg _) (by positivity)) hs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairValue_factor (g g' : Live B D → ℝ) (H H' : ℕ → Live B D → Live B D → ℝ)
    (n : ℕ) (p : Ordered B D) :
    pairValue g g' H H' n p = g p.2 * g' p.1 * H n p.2 p.1 * H' n p.2 p.1 * pairBase p := by
  simp only [pairValue,pairBase,div_eq_mul_inv,one_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_local_limit (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hK : aperture P.A 1 ≤ K)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hH : ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in U, ∀ l j, |H n l j| ≤ T ∧ |H' n l j| ≤ T)
    (hclose : PairClose P G η K J v θ H H') :
    Tendsto (fun x => localSum P (pairLoc P) (localPairs η G B K r t)
      (pairValue g g' H H') x - pairMean P v θ r t g g' x * (∫ z, kernel z))
      (typical J) (𝓝 0) := by
  obtain ⟨T,hT,hb⟩ := hH
  obtain ⟨V,hV,hv'⟩ := dot_bound hv hc.le hθ
  obtain ⟨M,hM,hm⟩ := off_kernel.bound continuous_kernel
  obtain ⟨R,hR,_,hg₀,hr'⟩ := u.population_bounds Z K hv hg hg'
  have hR' : 0 ≤ R := zero_le_one.trans hR
  refine close_limit (assigned_variable u Z hv hK hg hg' hr hc.le hθ)
    (R^2 / a * (M*R^2*(T+V))) fun ε he => ?_
  filter_upwards [u.pos,hr',(typical_global J).eventually hb,hclose ε he] with x hx hx' hb' hh
  rw [sub_sub_sub_cancel_right,localSum,assignedSum,mul_assoc (R^2/a)]
  apply pair_error hx hx'.1 hr (by positivity)
  intro p hp
  obtain ⟨hj,hl⟩ := mem_pairSet.mp hp
  rw [pairValue_factor,Pi.mul_apply,Pi.mul_apply]
  exact pair_term_bound hR' he.le (pairBase_nonneg p) (hm _) (hg₀ p.2).1 (hg₀ p.1).2
    (hb' p.2 p.1).2 (hv' x p.2)
    (hh p.2 (mem_group.mp hl).1 p.1 (mem_group.mp hj).1 (pair_diff hr hp))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_approx (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hK : aperture P.A 1 ≤ K)
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hH : ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in U, ∀ l j, |H n l j| ≤ T ∧ |H' n l j| ≤ T)
    (hclose : PairClose P G η K J v θ H H') :
    Approx P J (pairLoc P) (largePairs ν G B N r t) (localPairs η G B K r t)
      pairBase (pairValue g g' H H') (pairMean P v θ r t g g') := by
  refine ⟨?_,pair_local_limit u Z hv hK hg hg' hr hc hθ hH hclose⟩
  obtain ⟨T,hT,hb⟩ := hH
  obtain ⟨R,hR,hg₀⟩ := attribute_bound u.geo hv hg
  obtain ⟨S,hS,hg₁⟩ := attribute_bound u.geo hv hg'
  obtain ⟨M,hM,hm⟩ := pairMean_bound u.geo hv hg hg' r t hc.le hθ
  refine ⟨max M (R*S*T*T),hM.trans_le (le_max_left _ _),
    fun x => (hm x).trans (le_max_left _ _),?_⟩
  filter_upwards [hb] with n hn
  intro p _
  rw [pairValue_factor,abs_mul,abs_of_nonneg (pairBase_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (pairBase_nonneg _)
  apply le_trans _ (le_max_right _ _)
  rw [abs_mul,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hg₀ _) (hg₁ _) (abs_nonneg _) hR.le)
    (hn _ _).1 (abs_nonneg _) (by positivity)) (hn _ _).2 (abs_nonneg _) (by positivity)
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairApprox
section SourcePairSignal
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
namespace Cut
variable (A : Cut P G) {k : ℕ} {Q : ℕ → Live B D → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def firstSignal (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (n : ℕ) (l j : Live B D) : ℝ :=
  signal A.ρ (Q n l) (pairPoint (rootView ν n) P l j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def secondSignal (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (n : ℕ) (l j : Live B D) : ℝ :=
  signal A.ρ (Q n j) (pairPoint (rootView ν n) P l j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signal_bounds (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in U, ∀ l j,
      |A.firstSignal ν Q n l j| ≤ T ∧ |A.secondSignal ν Q n l j| ≤ T := by
  obtain ⟨T,hT,ht⟩ := signal_bound A.ρ
  exact ⟨T,hT,hq.mono fun _ hn l j => ⟨ht _ (hn.bounded l) _,ht _ (hn.bounded j) _⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem front_hit (s : Survey P G U (rootView ν)) :
    ∀ᶠ n in U, ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
      pairPoint (rootView ν n) P l j ∈ Moment.disk A.ρ →
      front P n (P.assign l.val j.val) = 1 := by
  filter_upwards [s.assigned_close 2 zero_lt_one] with n hn
  intro l j h hu
  let z := pairPoint (rootView ν n) P l j
  have hz : ‖z‖ ≤ 2 := by
    have hu' : len2 z < A.ρ^2 := by
      change 0 < A.ρ^2 - z.1^2 - z.2^2 at hu
      unfold len2
      linarith
    exact le_of_sq_le_sq ((norm_sq_le z).trans (hu'.le.trans (A.upper.trans (by norm_num))))
      (by norm_num)
  let y := pairRank (rootView ν n) P (j,l)
  have he : dist y z ≤ 1 := by rw [dist_comm]; exact hn _ _ h (.inl hz)
  have hh : ‖y‖ ≤ 3 := by
    rw [dist_eq_norm] at he
    linarith only [norm_sub_norm_le y z,hz,he]
  exact cutoff_one hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signals_product {ρ c : ℝ} (z : Pt) (a b d : ℝ) (q q' : Polynomial ℝ)
    (hc : z ∈ Moment.disk ρ → c = 1) :
    c * (a*b*signal ρ q z*signal ρ q' z/d) =
      a*b*Moment.weight ρ z*q.eval z.1*q'.eval z.1/d := by
  by_cases hz : z ∈ Moment.disk ρ
  · rw [hc hz,one_mul,signal,signal]
    calc
      _ = a*b*Real.sqrt (Moment.weight ρ z)^2*q.eval z.1*q'.eval z.1/d := by ring
      _ = _ := by rw [Real.sq_sqrt (Moment.weight_nonneg _ _)]
  rw [signal_off _ hz,weight_off hz]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_pair_eq (s : Survey P G U (rootView ν)) (hr : r ≠ t)
    (g g' : Live B D → ℝ) (Q : ℕ → Live B D → Polynomial ℝ) :
    ∀ᶠ n in U, largeSum P (pairLoc P) (largePairs ν G B A.K r t)
        (pairValue g g' (A.firstSignal ν Q) (A.secondSignal ν Q)) n =
      pairSum (rootView ν n) P ((rootView ν n).population G B A.K) r t g g'
        (Moment.weight A.ρ) (Q n) := by
  filter_upwards [A.front_hit s] with n hn
  rw [largeSum,largePairs,pairSet,sum_product,pairSum]
  refine congrArg (fun z : ℝ => z / (n:ℝ)^2) ?_
  refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
  have h : B.role l.val ≠ B.role j.val := by
    rw [(mem_group.mp hl).2,(mem_group.mp hj).2]
    exact hr
  exact signals_product (ρ := A.ρ) (c := front P n (P.assign l.val j.val))
    (pairPoint (rootView ν n) P l j) (g l) (g' j)
    |slope B D l - slope B D j| (Q n l) (Q n j) (hn _ _ h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_pair_limit (s : Survey P G U (rootView ν)) (Z : B.Routing) (hv : P.Generic v)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hz : A.Vanishes (rootView ν) v Q) (hg : g ∈ attributes P v)
    (hg' : g' ∈ attributes P v) (hr : r ≠ t) :
    Tendsto (largeSum P (pairLoc P) (largePairs ν G B A.K r t)
      (pairValue g g' (A.firstSignal ν Q) (A.secondSignal ν Q))) U (𝓝 0) := by
  apply (A.population_pair_weighted s Z (fun _ => rfl) hv hq hz hg hg' hr
    (Moment.continuous_weight _) (fun _ h => weight_off h)).congr'
  exact (A.large_pair_eq s hr g g' Q).mono fun _ hn => hn.symm
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairSignal
section SourcePairEnergy
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mean_sum_tendsto {α : Type*} (I : Finset α) (f : α → Τ → ℝ)
    (h : ∀ i ∈ I, Tendsto (mean P J (f i)) nested (𝓝 0)) :
    Tendsto (mean P J (fun x => ∑ i ∈ I, f i x)) nested (𝓝 0) := by
  induction I using Finset.induction_on with
  | empty =>
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [sum_empty]
    exact (mean_zero P J n).symm
  | @insert i I hi ih =>
    have ht := (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [add_zero] at ht
    refine ht.congr fun n => ?_
    simpa only [sum_insert hi,one_mul] using
      (mean_linear P J (f i) (fun x => ∑ j ∈ I, f j x) 1 1 n).symm
namespace Cut
variable (A : Cut P G) {k : ℕ} {Q : ℕ → Live B D → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_mean_zero (s : Survey P G U (rootView ν))
    (u : Survey P G (typical J) (moving η)) (Z : B.Routing) (hv : P.Generic v)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hz : A.Vanishes (rootView ν) v Q)
    (hN : aperture P.A 4 ≤ A.K) (hK : aperture P.A 1 ≤ K) (hJ : aperture P.A 4 ≤ J)
    (hi : ∀ᶠ x in typical J, (moving η x).population G B K ⊆
      (rootView ν x.2.1).population G B A.K)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hclose : PairClose P G η K J v θ (A.firstSignal ν Q) (A.secondSignal ν Q))
    (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) (hr : r ≠ t) :
    Tendsto (mean P J (pairMean P v θ r t g g')) nested (𝓝 0) :=
  (pair_mass s u Z hv hN hK hi hr).of_zero hJ
    (pair_approx u Z hv hK hg hg' hr hc hθ (A.signal_bounds hq) hclose)
    (A.large_pair_limit s Z hv hq hz hg hg' hr)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_mean_zero (s : Survey P G U (rootView ν))
    (u : Survey P G (typical J) (moving η)) (Z : B.Routing) (hv : P.Generic v)
    (hs : B.Spans D v) (hr : B.Redraws D v)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hz : A.Vanishes (rootView ν) v Q)
    (hN : aperture P.A 4 ≤ A.K) (hK : aperture P.A 1 ≤ K) (hJ : aperture P.A 4 ≤ J)
    (hi : ∀ᶠ x in typical J, (moving η x).population G B K ⊆
      (rootView ν x.2.1).population G B A.K)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hclose : PairClose P G η K J v θ (A.firstSignal ν Q) (A.secondSignal ν Q)) :
    Tendsto (mean P J (fun x => totalIntensity P ((First.dot (vec D v) (θ x))^2)))
      nested (𝓝 0) := by
  obtain ⟨f,hf,he⟩ := quadratic_identity s.geo hv hs hr
  simp_rw [he]
  refine mean_sum_tendsto univ (fun r x => ∑ t ∈ univ.erase r,
    ∑ j : Fin d, pairMean P v θ r t (f r j) (First.col (vec D v) j) x) ?_
  intro r _
  refine mean_sum_tendsto (univ.erase r) (fun t x =>
    ∑ j : Fin d, pairMean P v θ r t (f r j) (First.col (vec D v) j) x) ?_
  intro t ht
  exact mean_sum_tendsto univ (fun j => pairMean P v θ r t (f r j) (First.col (vec D v) j))
    fun j _ => A.pair_mean_zero s u Z hv hq hz hN hK hJ hi hc hθ hclose
      (hf r j) (coordinate_mem _ _ j) (mem_erase.mp ht).1.symm
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairEnergy
section SourcePairFit
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K N : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
variable {ν η : ℕ → ℕ} {θ : Τ → Fin d → ℝ} {M C ε : ℝ} {φ : Pt → ℝ}
    {H H' : ℕ → Live B D → Live B D → ℝ}
variable {A : Cut P G} {Q : ℕ → Live B D → Polynomial ℝ} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaledRank_spread {x : Τ} {p : Index} (h : 0 < x.1)
    (hp : p ∈ box x.2.2 (K*x.1)) :
    dist (P.scaledRank 0 x.2.1 p) (P.scaledRank 0 x.2.1 x.2.2) ≤
      ((x.1:ℝ) / x.2.1) * (‖P.A.toContinuousLinearMap‖ * K) := by
  rw [dist_eq_norm]
  have he : P.scaledRank 0 x.2.1 p - P.scaledRank 0 x.2.1 x.2.2 =
      ((x.1:ℝ) / x.2.1) • P.scaledRank x.2.2 x.1 p := by
    rw [Physical.scaledRank,Physical.scaledRank,Physical.scaledRank,← smul_sub,← map_sub,
      ← indexReal_sub,sub_sub_sub_cancel_right,smul_smul,div_mul_eq_mul_div,
      mul_inv_cancel₀ (by positivity : (x.1:ℝ) ≠ 0),one_div]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (x.1:ℝ)/x.2.1)]
  exact mul_le_mul_of_nonneg_left (rank_bound h hp) (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_spread (P : B.Physical D) (J K : ℕ) (he : 0 < ε) :
    ∀ᶠ x in typical J, ∀ p ∈ box x.2.2 (K*x.1),
      dist (P.scaledRank 0 x.2.1 p) (P.scaledRank 0 x.2.1 x.2.2) ≤ ε := by
  have hh := (typical_scale J).mul_const (‖P.A.toContinuousLinearMap‖ * K)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he),
    (typical_local J).eventually (eventually_gt_atTop 0)] with x hx ht
  exact fun _ hp => (scaledRank_spread ht hp).trans (le_of_lt hx)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.typical_hit (s : Survey P G U (rootView ν)) (J : ℕ)
    (hK : aperture P.A 1 ≤ K) (he : 0 < ε) :
    ∀ᶠ x in typical J, ∀ l j : Live B D, B.role l.val ≠ B.role j.val →
      micro P x (P.assign l.val j.val) ≠ 0 → ∀ p : B.Node, p.val ∈ box x.2.2 (K*x.1) →
      dist (pairPoint (rootView ν x.2.1) P l j) ((rootView ν x.2.1).pos P p) ≤ ε := by
  let M := ‖P.A.toContinuousLinearMap‖ * J + 1
  let e := min 1 (ε/3)
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [typical_spread P J K he',typical_center J,
    (typical_local J).eventually (eventually_gt_atTop 0),
    (typical_global J).eventually ((eventually_gt_atTop 0).filter_mono U_le),
    (typical_global J).eventually (s.assigned_close M he')] with x hx hc ht hn ha
  intro l j hr hm p hp
  let y := pairRank (rootView ν x.2.1) P (j,l)
  let z := P.scaledRank 0 x.2.1 x.2.2
  have hy : dist y z ≤ e :=
    hx _ (box_mono (Nat.mul_le_mul_right _ hK) (micro_box ht hm))
  have hz : ‖z‖ ≤ ‖P.A.toContinuousLinearMap‖ * J := rank_bound hn hc
  have hb : ‖y‖ ≤ M := by
    rw [dist_eq_norm] at hy
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le y z).trans hy)).trans
      (add_le_add hz (min_le_left _ _))
  have hu : dist (pairPoint (rootView ν x.2.1) P l j) y ≤ e := ha _ _ hr (.inr hb)
  have hv : dist z ((rootView ν x.2.1).pos P p) ≤ e := by
    rw [dist_comm]
    exact hx _ hp
  exact (dist_triangle _ y _).trans ((add_le_add hu ((dist_triangle _ z _).trans
    (add_le_add hy hv))).trans (by have hu : e ≤ ε/3 := min_le_right _ _; linarith))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem FlagFit.pair_close (hfit : FlagFit A v ν Q θ J K)
    (s : Survey P G U (rootView ν))
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hK : aperture P.A 1 ≤ K) :
    PairClose P G η K J v θ (A.firstSignal ν Q) (A.secondSignal ν Q) := by
  intro e he
  obtain ⟨b,hb,hb'⟩ := signal_close A.ρ (half_pos he)
  filter_upwards [hfit _ (half_pos he),(typical_global J).eventually hq,
    s.typical_hit J hK hb] with x hx hq' ht
  intro l hl j hj hd hm
  let z := pairPoint (rootView ν x.2.1) P l j
  have estimate (u : Live B D) (hu : u ∈ (moving η x).population G B K) :
      |signal A.ρ (Q x.2.1 u) z - First.dot (vec D v) (θ x) u| ≤ e := by
    obtain ⟨_,⟨⟨p,r⟩,hp,hp',_⟩⟩ := mem_active.mp (mem_population.mp hu)
    have hpos : p.val ∈ box x.2.2 (K*x.1) :=
      (mem_nodes (w := moving η x) (B := B) (J := K) (p := p)).mp hp'
    have hrow : B.atRole p r = u.val := hp
    have hu' : B.live D (B.atRole p r) := by rw [hrow]; exact u.property
    have hf := hx p hpos r hu'
    rw [show (⟨B.atRole p r,hu'⟩ : Live B D) = u from Subtype.ext hrow] at hf
    have hd' := hb' _ (hq'.bounded u) z _ (ht l j hd hm p hpos)
    exact (abs_sub_le _ _ _).trans ((add_le_add hd' hf).trans_eq (add_halves e))
  exact ⟨estimate l hl,estimate j hj⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourcePairFit
section SourceSweepFlagMass
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {N : ℕ} {ν η : ℕ → ℕ}
    {Q : ℕ → Live B D → Polynomial ℝ} {θ : Τ → Fin d → ℝ}
    {C ε : ℝ} {k : ℕ} {g : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagAmount (w : View) (P : B.Physical D) (K : ℕ) (g : Live B D → ℝ)
    (ψ : Pt → ℝ) :=
  (∑ i ∈ flagSet w B D K, ψ (flagRank w P i) * (flagBase P i * g (flagLabel i))) / (w.R:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagAmount_eq (w : View) (P : B.Physical D) (K : ℕ) (g : Live B D → ℝ)
    (ψ : Pt → ℝ) :
    flagAmount w P K g ψ = ∑ r : Fin 3, amount w.q w.R K (fun p =>
      observable P r g p * ψ (P.scaledRank w.q w.R p)) := by
  rw [flagAmount,sum_flagSet,sum_comm,sum_div]
  refine sum_congr rfl fun r _ => ?_
  unfold amount
  congr 1
  let f (p : B.Node) := observable P r g p.val * ψ (w.pos P p)
  calc
    _ = ∑ p ∈ w.nodes B K, f p := by
      refine sum_congr rfl fun p _ => ?_
      unfold f
      rw [observable,cells_node]
      split
      · exact mul_comm _ _
      rw [zero_mul]
    _ = _ := by
      rw [nodes_sum]
      refine sum_congr rfl fun p _ => ?_
      unfold f observable cells
      dsimp only
      split
      · rfl
      rw [zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.flag_limit (s : Survey P G F Y) (hv : P.Generic v)
    (hg : g ∈ attributes P v) {M : ℝ} {ψ : Pt → ℝ}
    (hψ : Continuous ψ) (hs : Off ψ M) (hk : aperture P.A M ≤ K) :
    Tendsto (fun i => flagAmount (Y i) P K g ψ) F (𝓝 (totalIntensity P g * ∫ z, ψ z)) := by
  simp_rw [flagAmount_eq]
  rw [totalIntensity,sum_mul]
  obtain ⟨f,hf,he⟩ := hg
  refine tendsto_finsetSum _ fun r _ => ?_
  simp_rw [observable_eq s.geo he,rate_eq s.geo he]
  exact s.live_limit hv r (hf r) hψ hs hk
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagBase_pos (hp : P.Geometry) (i : LiveFlag B D) : 0 < flagBase P i :=
  hp.speed_pos _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagBase_bound (hp : P.Geometry) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : View, 0 < w.R →
      (∑ i ∈ flagSet w B D K, flagBase P i) ≤ C*(w.R:ℝ)^2 := by
  obtain ⟨M,hM,hu⟩ := hp.upper
  have hh : 0 < cap K := by unfold cap; positivity
  refine ⟨cap K * (3*M),by positivity,fun w hr => ?_⟩
  have hc : ((flagSet w B D K).card:ℝ) ≤ cap K * (w.R:ℝ)^2 * 3 := by
    have he : (flagSet w B D K).card ≤ (w.nodes B K ×ˢ (univ : Finset (Fin 3))).card :=
      card_le_card_of_injOn Subtype.val (fun _ hi => mem_subtype.mp hi)
        Subtype.val_injective.injOn
    rw [card_product,card_univ,Fintype.card_fin] at he
    exact (Nat.cast_le.mpr he).trans (by push_cast;gcongr;exact nodes_card_le w B K hr)
  apply (sum_le_card_nsmul _ _ M (fun i _ => hu _ i.property)).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc hM.le).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_largeFlags {i : LiveFlag B D} {n : ℕ} :
    i ∈ largeFlags B D N n ↔ flagLoc i ∈ box 0 (N*n) :=
  mem_flagSet (w := rootView id n) (K := N) (i := i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_localFlags {i : LiveFlag B D} {x : Τ} :
    i ∈ localFlags B D K x ↔ flagLoc i ∈ box x.2.2 (K*x.1) :=
  mem_flagSet (w := moving id x) (K := K) (i := i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem localFlags_subset (B : Rooted S) (D : S.Data) (K : ℕ) (hJ : J+1 ≤ N) :
    ∀ᶠ x in typical J, localFlags B D K x ⊆ largeFlags B D N x.2.1 := by
  have he := (typical_scale J).const_mul (K:ℝ)
  rw [mul_zero] at he
  filter_upwards [typical_center J,he.eventually (gt_mem_nhds zero_lt_one),
    (typical_global J).eventually ((eventually_gt_atTop 0).filter_mono U_le)]
    with x hx hh hn
  have hk : K*x.1 ≤ x.2.1 := by
    rw [← mul_div_assoc] at hh
    exact_mod_cast ((div_lt_one (Nat.cast_pos.mpr hn : (0:ℝ) < x.2.1)).mp hh).le
  have hm : K*x.1 + J*x.2.1 ≤ N*x.2.1 := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hJ)
    rw [Nat.add_mul,one_mul]
    omega
  intro i hi
  exact mem_largeFlags.mpr (box_mono hm (mem_box_add (mem_localFlags.mp hi) hx))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_mass (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hN : aperture P.A 4 ≤ N) (hK : aperture P.A 1 ≤ K) (hJ : J+1 ≤ N) :
    Mass P J flagLoc (largeFlags B D N) (localFlags B D K) (flagBase P)
      (totalIntensity P 1) := by
  have ho : (1 : Live B D → ℝ) ∈ attributes P v := (attributes P v).one_mem
  refine ⟨.of_forall fun _ i _ => (flagBase_pos s.geo i).le,?_,
    localFlags_subset B D K hJ,?_,?_⟩
  · obtain ⟨M,hM,hu⟩ := flagBase_bound s.geo N
    exact ⟨M,hM,s.pos.mono fun n hn => hu (rootView ν n) hn⟩
  · have hh := s.flag_limit hv ho continuous_cutoff off_cutoff hN
    simp only [flagAmount,Pi.one_apply,mul_one] at hh
    exact hh
  have hh := u.flag_limit hv ho continuous_kernel off_kernel hK
  simp only [flagAmount,Pi.one_apply,mul_one] at hh
  exact hh
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagMass
section SourceSweepFlagDot
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {N : ℕ} {ν η : ℕ → ℕ}
    {Q : ℕ → Live B D → Polynomial ℝ} {θ : Τ → Fin d → ℝ}
    {C ε : ℝ} {k : ℕ} {g : Live B D → ℝ}
variable {T : Type*} [Fintype T]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagAmount_linear (w : View) (P : B.Physical D) (K : ℕ)
    (f : T → Live B D → ℝ) (c : T → ℝ) :
    flagAmount w P K (∑ j, c j • f j) kernel = ∑ j, c j * flagAmount w P K (f j) kernel := by
  simp only [flagAmount,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,← sum_div,
    mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_mul_zero {f c : ι → ℝ} (hf : Tendsto f F (𝓝 0)) (hc : 0 ≤ C)
    (hu : ∀ i, |c i| ≤ C) :
    Tendsto (fun i => c i * f i) F (𝓝 0) := by
  refine to_zero C fun e he => ?_
  filter_upwards [hf.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < e by simpa using he))]
    with i hi
  rw [abs_mul]
  exact mul_le_mul (hu i) (le_of_lt hi) (abs_nonneg _) hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.flag_finite (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hK : aperture P.A 1 ≤ K)
    {f : T → Live B D → ℝ} (hf : ∀ j, f j ∈ attributes P v)
    {c : Τ → T → ℝ} (hc : 0 ≤ C) (hu : ∀ x j, |c x j| ≤ C) :
    let a := fun x => ∑ j, c x j • f j
    ∃ M : ℝ, 0 < M ∧ (∀ x, |totalIntensity P (a x)| ≤ M) ∧
      Tendsto (fun x => flagAmount (moving η x) P K (a x) kernel -
        totalIntensity P (a x) * ∫ z, kernel z) (typical J) (𝓝 0) := by
  let a := fun x => ∑ j, c x j • f j
  let y := fun j => totalIntensity P (f j)
  have he (x : Τ) : totalIntensity P (a x) = ∑ j, c x j * y j := by
    unfold a
    have H := faithful u.geo hv
    rw [H.sum _ _ (fun j _ => (attributes P v).smul_mem (hf j) _)]
    exact sum_congr rfl fun j _ => H.smul _ _ (hf j)
  have hn : 0 ≤ ∑ j, C * |y j| := sum_nonneg fun _ _ => mul_nonneg hc (abs_nonneg _)
  refine ⟨(∑ j, C * |y j|) + 1,by positivity,fun x => ?_,?_⟩
  · rw [he]
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu x j) (abs_nonneg _)
  let e (j : T) (x : Τ) :=
    flagAmount (moving η x) P K (f j) kernel - y j * ∫ z, kernel z
  have ht (j : T) : Tendsto (e j) (typical J) (𝓝 0) := by
    simpa only [e,y,sub_self] using
      (u.flag_limit hv (hf j) continuous_kernel off_kernel hK).sub_const
        (totalIntensity P (f j) * ∫ z, kernel z)
  have hl := tendsto_finsetSum (univ : Finset T) fun j _ =>
    flag_mul_zero (c := fun x => c x j) (ht j) hc (fun x => hu x j)
  rw [sum_const_zero] at hl
  refine hl.congr fun x => ?_
  rw [he]
  simp only [e,flagAmount_linear,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.flag_dot (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hK : aperture P.A 1 ≤ K) (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hg : g ∈ attributes P v)
    (hz : ∀ j, totalIntensity P (g * First.col (vec D v) j) = 0) :
    Tendsto (fun x => flagAmount (moving η x) P K
      (g * First.dot (vec D v) (θ x)) kernel) (typical J) (𝓝 0) := by
  let f := fun j => g * First.col (vec D v) j
  have hf : ∀ j, f j ∈ attributes P v :=
    fun j => (attributes P v).mul_mem hg (coordinate_mem _ _ j)
  have he (x : Τ) : (∑ j, θ x j • f j) = g * First.dot (vec D v) (θ x) := by
    simp only [First.dot,mul_sum,mul_smul_comm,f]
  have h0 (x : Τ) : totalIntensity P (g * First.dot (vec D v) (θ x)) = 0 := by
    rw [(faithful u.geo hv).expand (coordinate_mem P v) hg]
    simp only [hz,zero_mul,sum_const_zero]
  obtain ⟨_,_,_,ht⟩ := u.flag_finite hv hK hf hc hθ
  simpa only [he,h0,zero_mul,sub_zero] using ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.flag_dot_sq (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hK : aperture P.A 1 ≤ K) (hc : 0 ≤ C) (hθ : ∀ x j, |θ x j| ≤ C) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, |totalIntensity P (First.dot (vec D v) (θ x) ^ 2)| ≤ M) ∧
      Tendsto (fun x =>
        flagAmount (moving η x) P K (First.dot (vec D v) (θ x) ^ 2) kernel -
        totalIntensity P (First.dot (vec D v) (θ x) ^ 2) * ∫ z, kernel z)
        (typical J) (𝓝 0) := by
  let f := fun j : Fin d × Fin d =>
    First.col (vec D v) j.1 * First.col (vec D v) j.2
  let c := fun x (j : Fin d × Fin d) => θ x j.1 * θ x j.2
  have hf : ∀ j, f j ∈ attributes P v :=
    fun j => (attributes P v).mul_mem (coordinate_mem _ _ j.1) (coordinate_mem _ _ j.2)
  have hb (x : Τ) (j : Fin d × Fin d) : |c x j| ≤ C*C := by
    unfold c
    rw [abs_mul]
    exact mul_le_mul (hθ x _) (hθ x _) (abs_nonneg _) hc
  have he (x : Τ) : (∑ j, c x j • f j) = First.dot (vec D v) (θ x) ^ 2 := by
    rw [sq,First.dot,Fintype.sum_prod_type,sum_mul_sum]
    simp only [f,c,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  simpa only [he] using u.flag_finite hv hK hf (mul_nonneg hc hc) hb
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagDot
section SourceSweepFlagApprox
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {N : ℕ} {ν η : ℕ → ℕ}
    {Q : ℕ → Live B D → Polynomial ℝ} {θ : Τ → Fin d → ℝ}
    {C ε : ℝ} {k : ℕ} {g : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem micro_le (P : B.Physical D) (x : Τ) (p : Index) : |micro P x p| ≤ 1 := by
  rw [micro,abs_of_nonneg (kernel_nonneg _),kernel,Moment.weight]
  refine max_le zero_le_one ?_
  rw [one_pow]
  exact (sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_flag_error (hp : P.Geometry) (η : ℕ → ℕ)
    (f : ℕ → LiveFlag B D → ℝ) (b : Τ → Live B D → ℝ)
    (hc : 0 ≤ C) (h : ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J,
      ∀ i ∈ localFlags B D K x, micro P x (flagLoc i) ≠ 0 →
        |f x.2.1 i - b x (flagLabel i)| ≤ C * e) :
    Tendsto (fun x =>
      localSum P flagLoc (localFlags B D K) (fun n i => flagBase P i * f n i) x -
        flagAmount (moving η x) P K (b x) kernel) (typical J) (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := flagBase_bound hp K
  refine to_zero (M*C) fun e he => ?_
  filter_upwards [h e he,(typical_local J).eventually (eventually_gt_atTop 0)] with x hx hr
  let V := localFlags B D K x
  let t (i : LiveFlag B D) := micro P x (flagLoc i)
  change |(∑ i ∈ V, t i * (flagBase P i * f x.2.1 i)) / (x.1:ℝ)^2 -
    (∑ i ∈ V, t i * (flagBase P i * b x (flagLabel i))) / (x.1:ℝ)^2| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (x.1:ℝ)),div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ i ∈ V, flagBase P i * (C*e)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hb := (flagBase_pos hp i).le
    by_cases hz : t i = 0
    · rw [hz,zero_mul,zero_mul,sub_zero,abs_zero]
      exact mul_nonneg hb (mul_nonneg hc he.le)
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (mul_nonneg hb (abs_nonneg _))
      (micro_le P x (flagLoc i))).trans (mul_le_mul_of_nonneg_left (hx i hi hz) hb)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hm (moving id x) hr)
    (mul_nonneg hc he.le)).trans_eq (by change M*(x.1:ℝ)^2*(C*e) = _; ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem FlagFit.close {A : Cut P G} (h : FlagFit A v ν Q θ J K)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in typical J, ∀ i ∈ localFlags B D K x,
      |flagSignal A.ρ P ν Q x.2.1 i - First.dot (vec D v) (θ x) (flagLabel i)| ≤ e := by
  filter_upwards [h e he] with x hx
  exact fun i hi => hx i.val.1 (mem_localFlags.mp hi) i.val.2 i.property
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_approx_of (hp : P.Geometry) (J K N : ℕ)
    {f : ℕ → LiveFlag B D → ℝ} {m : Τ → ℝ}
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ x, |m x| ≤ M)
    (hf : ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in U, ∀ i, |f n i| ≤ T)
    (ht : Tendsto (fun x =>
      localSum P flagLoc (localFlags B D K) (fun n i => flagBase P i * f n i) x -
        m x * ∫ z, kernel z) (typical J) (𝓝 0)) :
    Approx P J flagLoc (largeFlags B D N) (localFlags B D K) (flagBase P)
      (fun n i => flagBase P i * f n i) m := by
  obtain ⟨M,hM,hu⟩ := hb
  obtain ⟨T,_,hv⟩ := hf
  refine ⟨⟨max M T,hM.trans_le (le_max_left _ _),fun x => (hu x).trans (le_max_left _ _),
    ?_⟩,ht⟩
  filter_upwards [hv] with n hn
  intro i _
  have hh := (flagBase_pos hp i).le
  rw [abs_mul,abs_of_nonneg hh,mul_comm (max M T)]
  exact mul_le_mul_of_nonneg_left ((hn i).trans (le_max_right _ _)) hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_square_error {s t e M : ℝ} (hm : |s| ≤ M)
    (h₁ : |s - t| ≤ 1) (he : |s - t| ≤ e) :
    |s^2 - t^2| ≤ (2*M+1)*e := by
  have ht : |t| ≤ M+1 := by
    have hh := abs_sub_le t s 0
    rw [sub_zero,sub_zero,abs_sub_comm t s] at hh
    linarith
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le s t).trans (by linarith)) he (abs_nonneg _)
    (by linarith [abs_nonneg s])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagAmount_smul (w : View) (P : B.Physical D) (K : ℕ)
    (g : Live B D → ℝ) (c : ℝ) :
    flagAmount w P K (c • g) kernel = c * flagAmount w P K g kernel := by
  rw [flagAmount,flagAmount,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_product_error {a b s t u e M T W : ℝ}
    (hm : |u| ≤ M) (hs : |s| ≤ T) (hb : |b| ≤ W)
    (ha : |a - b| ≤ e) (ht : |s - t| ≤ e) :
    |u*a*s - b*(u*t)| ≤ M*(T+W)*e := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have hp : 0 ≤ M := (abs_nonneg _).trans hm
  have hw : 0 ≤ W := (abs_nonneg _).trans hb
  rw [show u*a*s - b*(u*t) = u*((a-b)*s + b*(s-t)) by ring, abs_mul,mul_assoc M]
  refine mul_le_mul hm ((abs_add_le _ _).trans ?_) (abs_nonneg _) hp
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hs (abs_nonneg _) he)
    (mul_le_mul hb ht (abs_nonneg _) hw)).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem momentFactor_continuous (ρ : ℝ) (p : Moment.Poly) :
    Continuous (momentFactor ρ p) :=
  (Moment.continuous_weight _).sqrt.mul (Moment.continuous_value _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem momentFactor_off (ρ : ℝ) (p : Moment.Poly) : Off (momentFactor ρ p) (|ρ|+1) := by
  apply (Transverse.fits_disk ρ).off
  intro z hz
  rw [momentFactor,weight_off hz,Real.sqrt_zero,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def centerFactor (P : B.Physical D) (ρ : ℝ) (p : Moment.Poly) (x : Τ) :=
  momentFactor ρ p (P.scaledRank 0 x.2.1 x.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem momentFactor_close (P : B.Physical D) (ν : ℕ → ℕ) (J : ℕ)
    (ρ : ℝ) (p : Moment.Poly) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in typical J, ∀ i : LiveFlag B D, micro P x (flagLoc i) ≠ 0 →
      |momentFactor ρ p (flagRank (rootView ν x.2.1) P i) - centerFactor P ρ p x| ≤ e := by
  obtain ⟨β,hβ,hc⟩ := Metric.uniformContinuous_iff.mp
    ((momentFactor_off ρ p).compact.uniformContinuous_of_continuous
      (momentFactor_continuous _ _)) e he
  filter_upwards [(typical_scale J).eventually (gt_mem_nhds hβ),
    (typical_local J).eventually (eventually_gt_atTop 0)] with x hx ht
  intro i hi
  rw [← Real.dist_eq]
  exact (hc ((global_difference ht hi).trans_lt hx)).le
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_signal_bound (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in U, ∀ i : LiveFlag B D, |flagSignal A.ρ P ν Q n i| ≤ T := by
  obtain ⟨T,hT,ht⟩ := signal_bound A.ρ
  exact ⟨T,hT,hq.mono fun _ hn i => ht _ (hn.bounded (flagLabel i)) _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_approx (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hK : aperture P.A 1 ≤ K) (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hfit : FlagFit A v ν Q θ J K) :
    Approx P J flagLoc (largeFlags B D A.K) (localFlags B D K) (flagBase P)
      (A.energyValue ν Q) (fun x => totalIntensity P (First.dot (vec D v) (θ x) ^ 2)) := by
  obtain ⟨M,hM,hm,hl⟩ := u.flag_dot_sq hv hK hc.le hθ
  obtain ⟨T,hT,ht⟩ := A.flag_signal_bound hq
  let f := fun n i => flagSignal A.ρ P ν Q n i ^ 2
  let b := fun x => First.dot (vec D v) (θ x) ^ 2
  refine flag_approx_of (f := f) u.geo J K A.K ⟨M,hM,hm⟩ ⟨T^2,by positivity,?_⟩ ?_
  · filter_upwards [ht] with n hn
    intro i
    rw [show f n i = _ from rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hn i) 2
  have he : ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J,
      ∀ i ∈ localFlags B D K x, micro P x (flagLoc i) ≠ 0 →
        |f x.2.1 i - b x (flagLabel i)| ≤ (2*T+1)*e := by
    intro e he
    filter_upwards [(typical_global J).eventually ht, hfit.close he, hfit.close zero_lt_one]
      with x hx hd ho
    intro i hi _
    exact flag_square_error (hx i) (ho i hi) (hd i hi)
  have ha := local_flag_error u.geo η f b (by positivity : 0 ≤ 2*T+1) he
  simpa only [b,sub_add_sub_cancel,zero_add] using ha.add hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem moment_approx (u : Survey P G (typical J) (moving η))
    (hv : P.Generic v) (hK : aperture P.A 1 ≤ K) (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hfit : FlagFit A v ν Q θ J K) (hg : g ∈ attributes P v)
    (hz : ∀ j, totalIntensity P (g * First.col (vec D v) j) = 0) (p : Moment.Poly) :
    Approx P J flagLoc (largeFlags B D A.K) (localFlags B D K) (flagBase P)
      (A.momentValue ν Q g p) 0 := by
  obtain ⟨M,hM,hm⟩ := attribute_bound u.geo hv hg
  obtain ⟨T,hT,ht⟩ := A.flag_signal_bound hq
  obtain ⟨W,hW,hw⟩ := (momentFactor_off A.ρ p).bound (momentFactor_continuous _ _)
  let f (n : ℕ) (i : LiveFlag B D) :=
    g (flagLabel i) * momentFactor A.ρ p (flagRank (rootView ν n) P i) *
      flagSignal A.ρ P ν Q n i
  let b := fun x => centerFactor P A.ρ p x • (g * First.dot (vec D v) (θ x))
  refine flag_approx_of (f := f) (m := 0) u.geo J K A.K
    ⟨1,zero_lt_one,fun _ => by simp⟩ ⟨M*W*T,by positivity,?_⟩ ?_
  · filter_upwards [ht] with n hn
    intro i
    unfold f
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hm _) (hw _) (abs_nonneg _) hM.le)
      (hn i) (abs_nonneg _) (mul_nonneg hM.le hW.le)
  have he : ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J,
      ∀ i ∈ localFlags B D K x, micro P x (flagLoc i) ≠ 0 →
        |f x.2.1 i - b x (flagLabel i)| ≤ M*(T+W)*e := by
    intro e he
    filter_upwards [(typical_global J).eventually ht, hfit.close he,
      momentFactor_close P ν J A.ρ p he] with x hx hd ho
    intro i hi hu
    exact flag_product_error (hm (flagLabel i)) (hx i) (hw _) (ho i hu) (hd i hi)
  have ha := local_flag_error u.geo η f b (by positivity : 0 ≤ M*(T+W)) he
  have hb : Tendsto (fun x => flagAmount (moving η x) P K (b x) kernel) (typical J) (𝓝 0) := by
    simp only [b,flagAmount_smul]
    exact flag_mul_zero (u.flag_dot hv hK hc.le hθ hg hz) hW.le (fun _ => hw _)
  simpa only [Pi.zero_apply,zero_mul,sub_zero,sub_add_cancel,zero_add] using ha.add hb
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagApprox
section SourceSweepEnergy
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
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nonzero (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hs : B.Spans D v) (hr : B.Redraws D v)
    (he : 0 < ε) (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hJ : aperture P.A 4 ≤ J) (hN : J+1 ≤ A.K) (hK : aperture P.A 1 ≤ K)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C) (hfit : FlagFit A v ν Q θ J K) :
    ¬ A.Vanishes (rootView ν) v Q := by
  intro hz
  have hn := hJ.trans ((Nat.le_succ J).trans hN)
  have hi := s.includes K hN η
  have ht := A.energy_mean_zero s u Z hv hs hr hq hz hn hK hJ hi hc hθ
    (hfit.pair_close s hq hK)
  have hh := ht.sub ((flag_mass s u hv hn hK hN).compare hJ
    (A.energy_approx u hv hK hc hθ hq hfit))
  simp only [sub_sub_cancel,sub_zero] at hh
  have hl := nested_global.eventually (A.energy_lower s Z he hq)
  obtain ⟨n,h₁,h₂⟩ := nested_exists
    (hl.and (hh.eventually (gt_mem_nhds (half_pos he))))
  rw [← A.large_energy] at h₁
  exact (not_lt.mpr h₁) h₂
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepEnergy
end
section
section SourceFiniteAnchor
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Anchor (B : Rooted S) {D : S.Data} (G : Schedule D.tests) where
  rich : B.Rich G
  route : B.Routing
  p : B.Node
  selected : B.chosen D p
  transverse : ∀ i j : Fin 3, i ≠ j → ¬ Routing.aligned D p i j
  level : ℕ → ℕ
  level_ge : ∀ j, j ≤ level j
  E : ℕ → Index → Prop
  enough : ∀ j, ∃ c : ℝ, 0 < c ∧ Homogeneous (fun x => gate (E j x)) c
  pattern : ∀ j x, E j x → ∃ q : B.Node, q.val = x ∧ B.chosen D q ∧
    ¬ B.bad G (level j) x ∧ B.similar D q p (dyad j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rich.anchor (h : B.Rich G) : Nonempty (Anchor B G) := by
  obtain ⟨p,hp,ht⟩ := Routing.transverse_exists h
  obtain ⟨R⟩ := h.good.routing
  have hh (j) := ((eventually_ge_atTop j).and (h.support hp (dyad_pos j))).exists
  choose level hl hu using hh
  choose E c hc hc' he using hu
  exact ⟨⟨h,R,p,hp,ht,level,hl,E,fun j => ⟨_,hc j,hc' j⟩,he⟩⟩
namespace Anchor
variable (A : Anchor B G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def w (i : Fin 3) : Vec := (mesh L a)⁻¹ • B.velocity D (B.atRole A.p i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def m (i : Fin 3) : ℝ := B.slope (B.atRole A.p i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem w_ne (i : Fin 3) : A.w i ≠ 0 :=
  smul_ne_zero (inv_pos.mpr (mesh_pos S)).ne' (A.route.velocity_ne A.rich.good _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem w_det {i j : Fin 3} (h : i ≠ j) : det (A.w i) (A.w j) ≠ 0 := by
  have hp := A.transverse i j h
  have hu := (mesh_pos S).ne'
  unfold Routing.aligned at hp
  have he (x y : Vec) : det ((mesh L a)⁻¹ • x) ((mesh L a)⁻¹ • y) =
      (mesh L a)⁻¹ * (mesh L a)⁻¹ * det x y := by
    simp [det]
    ring
  rw [w, w, he]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hu)) hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem m_ne {i j : Fin 3} (h : i ≠ j) : A.m i ≠ A.m j := by
  have he : a ≤ |A.m i - A.m j| := B.cross (i := (A.p,i)) (j := (A.p,j)) h
  intro hi
  rw [hi, sub_self, abs_zero] at he
  exact (S.patch 0).pos.not_ge he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Prepared (q : ℕ → Index) (T : ℕ → ℕ) : Prop where
  grows : Tendsto T U atTop
  wide : ∀ j b C : ℕ, ∀ᶠ n in U, Wide (A.E j) (q n) (T n / (b+1)) C
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Tested (q : Index) (T n : ℕ) : Prop :=
  n ≤ T ∧ ∀ j ≤ n, ∀ b ≤ n, ∀ C ≤ n, Wide (A.E j) q (T/(b+1)) C
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer {ι : Type*} {F : Filter ι} (q : ι → Index) (T : ι → ℕ)
    (ht : Tendsto T F atTop)
    (hw : ∀ j b C : ℕ, ∀ᶠ i in F, Wide (A.E j) (q i) (T i/(b+1)) C)
    (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) :
    ∀ᶠ i in F, P (q i) (T i) := by
  have hh (n : ℕ) : ∀ᶠ i in F, A.Tested (q i) (T i) n :=
    (ht.eventually (eventually_ge_atTop n)).and
      ((eventually_all_finite (Set.finite_Iic n)).mpr fun j _ =>
       (eventually_all_finite (Set.finite_Iic n)).mpr fun b _ =>
       (eventually_all_finite (Set.finite_Iic n)).mpr fun C _ => hw j b C)
  by_contra he
  have hf : ∃ᶠ i in F, ¬ P (q i) (T i) := not_eventually.mp he
  choose u hu hu' using fun n => (hf.and_eventually (hh n)).exists
  have hpre : A.Prepared (q ∘ u) (T ∘ u) := by
    refine ⟨tendsto_atTop.mpr ?_, ?_⟩
    · intro k
      filter_upwards [(eventually_ge_atTop k).filter_mono U_le] with n hn
      exact hn.trans (hu' n).1
    · intro j b C
      filter_upwards [(eventually_ge_atTop (j+b+C)).filter_mono U_le] with n hn
      exact (hu' n).2 j (by omega) b (by omega) C (by omega)
  obtain ⟨n, hn⟩ := (hp _ _ hpre).exists
  exact hu n hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) :
    ∀ᶠ T in atTop, P (0,0) T := by
  apply A.transfer (fun _ => (0,0)) id tendsto_id _ P hp
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  exact (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
    (RectMean.wide hm.1 hc C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem localCenters (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) (K : ℕ) :
    ∀ᶠ t in typical K, P t.2.2 t.1 := by
  apply A.transfer (fun t : Τ => t.2.2) (fun t => t.1) (typical_local K) _ P hp
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  have hw := eventually_typical.mp (Homogeneous.wide hm hc C K)
  apply eventually_typical.mpr
  intro ε hε
  exact (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually (hw ε hε)
variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.large (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n) :
    Tendsto r U atTop :=
  tendsto_atTop_mono' U hr (tendsto_natCast_atTop_atTop.comp h.grows)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.larger (h : A.Prepared q T) {T' : ℕ → ℕ}
    (ht : ∀ᶠ n in U, T n ≤ T' n) : A.Prepared q T' := by
  refine ⟨tendsto_atTop_mono' U ht h.grows, ?_⟩
  intro j b C
  filter_upwards [h.wide j b C, ht] with n hn hn'
  exact fun k hk => hn k ((Nat.div_le_div_right hn').trans hk)
end Anchor
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteAnchor
section SourceFiniteSample
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}
namespace Anchor
variable (A : Anchor B G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def target (q : Index) (t : ℝ) (y : Vec) : Index := q + lowerCell (t • y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem target_mem (q : Index) {t : ℝ} (ht : 0 < t) (y : Vec) (b : ℕ) :
    target q t y ∈ box q (⌈((b : ℝ)+1)*l1 y + 2⌉₊ * ⌈t/(b+1)⌉₊) := by
  let k := ⌈t/(b+1)⌉₊
  let C := ((b : ℝ)+1)*l1 y + 2
  have hb : (0 : ℝ) < (b:ℝ)+1 := by positivity
  have hk : t ≤ k * ((b:ℝ)+1) := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hk' : (1 : ℝ) ≤ k := by
    have hpos : (0 : ℝ) < k := (div_pos ht hb).trans_le (Nat.le_ceil _)
    have hp : 0 < k := by exact_mod_cast hpos
    exact_mod_cast hp
  apply box_of_index
  rw [target, add_sub_cancel_left, Nat.cast_mul]
  have hh := l1_add (indexReal (lowerCell (t • y)) - t • y) (t • y)
  rw [sub_add_cancel, l1_scale, abs_of_pos ht] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg k))
  unfold C
  linarith only [hh, lowerCell_gap (t • y), hk', mul_le_mul_of_nonneg_right hk (l1_nonneg y)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem target_close {q : Index} {t : ℝ} (ht : 0 < t) (y : Vec) (b : ℕ)
    {p : B.Node} (hp : p.val ∈ box (target q t y) (2*⌈t/(b+1)⌉₊)) :
    l1 (B.scaled q t p - y) ≤ 4/((b:ℝ)+1) + 8/t := by
  let k := ⌈t/(b+1)⌉₊
  have he : B.scaled q t p - y = t⁻¹ • (B.cellPoint p - indexReal q - t • y) := by
    rw [smul_sub, inv_smul_smul₀ ht.ne', scaled]
  have h₁ := index_bound hp
  rw [target, indexReal_add, Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ : l1 (B.cellPoint p - indexReal q - t • y) ≤ 4*k+4 := by
    rw [sub_sub]
    apply (l1_triangle _ (indexReal p) _).trans
    apply (add_le_add (B.cell_error p)
      (l1_triangle _ (indexReal q + indexReal (lowerCell (t • y))) _)).trans
    rw [add_sub_add_left_eq_sub]
    apply (add_le_add le_rfl (add_le_add h₁ (lowerCell_gap _))).trans
    unfold k
    linarith
  rw [he, l1_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  apply h₂.trans
  have hk : (k : ℝ) < t / ((b : ℝ)+1) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [hk]
variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.draw (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    (j : ℕ) (y : Vec) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, ∃ p : B.Node, A.E j p ∧ l1 (B.scaled (q n) (r n) p - y) ≤ ε := by
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (show 0 < ε/8 by positivity)
  have hlarge := h.large hr
  let C := ⌈((b : ℝ)+1)*l1 y+2⌉₊
  filter_upwards [h.wide j b C, hr, hlarge.eventually (eventually_gt_atTop 0),
    (tendsto_order.mp (hlarge.const_div_atTop 8)).2 _ (half_pos hε)] with n hn hn' hrn hsmall
  let k := ⌈r n/(b+1)⌉₊
  have hk : T n / (b+1) ≤ k := by
    have hh : (T n : ℝ) ≤ k * ((b:ℝ)+1) :=
      hn'.trans ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))
    apply (Nat.div_le_iff_le_mul (Nat.succ_pos b)).mpr
    have h' : T n ≤ k*(b+1) := by exact_mod_cast hh
    rw [Nat.succ_eq_add_one]
    omega
  obtain ⟨x,hx,hE⟩ := hn k hk _ (target_mem (q n) hrn y b)
  obtain ⟨p,hp,_⟩ := A.pattern j x hE
  rw [← hp] at hx hE
  refine ⟨p,hE,(target_close hrn y b hx).trans ?_⟩
  rw [show 4 / ((b : ℝ)+1) = 4*(1/((b : ℝ)+1)) by ring]
  linarith only [hb,hsmall]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Drawn (A : Anchor B G) (q : ℕ → Index) (r : ℕ → ℝ) (y : Vec) where
  node : ℕ → B.Node
  depth : ℕ → ℕ
  growing : Tendsto depth U atTop
  positive : ∀ᶠ n in U, 0 < r n
  hit : ∀ᶠ n in U, A.E (depth n) (node n)
  ready : ∀ᶠ n in U,
    ((depth n : ℝ)+1) * ((G.start (A.level (depth n)) : ℝ)+1) ≤ r n
  atTarget : Tendsto (fun n => B.scaled (q n) (r n) (node n)) U (𝓝 y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.sample (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n) (y : Vec) :
    Nonempty (Drawn A q r y) := by
  let e := fun j n (p : B.Node) => A.E j p ∧ l1 (B.scaled (q n) (r n) p - y) ≤ dyad j
  let test := fun (j n : ℕ) => ((j : ℝ)+1) * ((G.start (A.level j) : ℝ)+1) ≤ r n ∧ ∃ p, e j n p
  have hh (j) : ∀ᶠ n in U, test j n :=
    ((h.large hr).eventually (eventually_ge_atTop _)).and (h.draw hr j y (dyad_pos j))
  obtain ⟨ν,hν,hv⟩ := slow test hh
  let p := fun n => Classical.epsilon (e (ν n) n)
  have he : ∀ᶠ n in U, e (ν n) n (p n) :=
    hv.mono fun n hn => Classical.epsilon_spec (hn (ν n) le_rfl).2
  refine ⟨⟨p,ν,hν,(h.large hr).eventually (eventually_gt_atTop 0),
    he.mono (fun _ hn => hn.1), hv.mono (fun n hn => (hn (ν n) le_rfl).1),?_⟩⟩
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [he, (tendsto_order.mp (dyad_zero.comp hν)).2 _ hε] with n hn hn'
  exact hn.2.trans hn'.le
variable {y : Vec}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem close_real {x y e : ℕ → ℝ} {a : ℝ} (hy : Tendsto y U (𝓝 a))
    (he : Tendsto e U (𝓝 0)) (h : ∀ᶠ n in U, |x n - y n| ≤ e n) :
    Tendsto x U (𝓝 a) := by
  have ht := hy.sub he
  have ht' := hy.add he
  rw [sub_zero] at ht
  rw [add_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ht'
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).1]
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).2]
namespace Drawn
variable (Z : Drawn A q r y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fresh : ∀ᶠ n in U, ¬ B.bad G (A.level (Z.depth n)) (Z.node n) ∧
    B.similar D (Z.node n) A.p (dyad (Z.depth n)) := by
  filter_upwards [Z.hit] with n hn
  obtain ⟨p,hp,_,hb,he⟩ := A.pattern _ _ hn
  exact ⟨hb, (Subtype.ext hp : p = Z.node n) ▸ he⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem attr (i : Fin 3) (c : Fin 3) :
    Tendsto (fun n => B.attr D (Z.node n) i c) U (𝓝 (B.attr D A.p i c)) :=
  close_real tendsto_const_nhds (dyad_zero.comp Z.growing)
    (Z.fresh.mono fun _ hn => (hn.2 _ _).le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slope (i : Fin 3) : Tendsto (fun n => B.slope (B.atRole (Z.node n) i)) U (𝓝 (A.m i)) :=
  Z.attr i 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speedX (i : Fin 3) :
    Tendsto (fun n => B.wx D (B.atRole (Z.node n) i)) U (𝓝 (B.wx D (B.atRole A.p i))) :=
  Z.attr i 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speedY (i : Fin 3) :
    Tendsto (fun n => B.wy D (B.atRole (Z.node n) i)) U (𝓝 (B.wy D (B.atRole A.p i))) :=
  Z.attr i 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small :
    Tendsto (fun n => dyad (A.level (Z.depth n))) U (𝓝 0) :=
  dyad_zero.comp (tendsto_atTop_mono' U (.of_forall fun _ => A.level_ge _) Z.growing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem threshold :
    Tendsto (fun n => (G.start (A.level (Z.depth n)) : ℝ) / r n) U (𝓝 0) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Z.growing
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [Z.positive] with n hn
    positivity
  · filter_upwards [Z.positive, Z.ready] with n hn hrn
    rw [Function.comp_apply, div_le_div_iff₀ hn (by positivity)]
    linarith only [hrn, Nat.cast_nonneg (α := ℝ) (Z.depth n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include Z in
theorem large : Tendsto r U atTop := by
  apply tendsto_atTop_mono' U _ (tendsto_natCast_atTop_atTop.comp Z.growing)
  filter_upwards [Z.ready] with n hn
  change (Z.depth n : ℝ) ≤ r n
  exact le_trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))) hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit Z in
theorem floor_limit (s : ℝ) (hr : Tendsto r U atTop) :
    Tendsto (fun n => (⌊s*r n⌋ : ℝ)/r n) U (𝓝 s) := by
  apply close_real tendsto_const_nhds (hr.const_div_atTop 1)
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  have he : ((⌊s*r n⌋ : ℝ)/r n - s) = ((⌊s*r n⌋ : ℝ) - s*r n)/r n := by field_simp
  rw [he, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (s*r n)],
      by linarith only [Int.floor_le (s*r n)]⟩) hn.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exceeds {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ n in U, G.start (A.level (Z.depth n)) < (⌊s*r n⌋).natAbs := by
  have hh := (floor_limit s Z.large).abs
  have hlt : ∀ᶠ n in U,
      (G.start (A.level (Z.depth n)) : ℝ)/r n < |(⌊s*r n⌋ : ℝ)/r n| :=
    Z.threshold.eventually_lt hh (abs_pos.mpr hs)
  filter_upwards [hlt, Z.positive] with n hn hrn
  rw [abs_div, abs_of_pos hrn, div_lt_div_iff_of_pos_right hrn] at hn
  rw [← Int.cast_abs] at hn
  have hh : (G.start (A.level (Z.depth n)) : ℤ) < |⌊s*r n⌋| := by exact_mod_cast hn
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_slope (i : Fin 3) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ n in U,
      let v := A.route.slopeAt (Z.node n,i) ⌊s*r n⌋
      let l := B.atRole (Z.node n) i
      |v.1 - B.wx D l| ≤ dyad (A.level (Z.depth n)) ∧
      |v.2 - B.wy D l| ≤ dyad (A.level (Z.depth n)) := by
  filter_upwards [Z.exceeds hs, Z.fresh] with n hn hf
  have he := B.accurate G A.rich.good A.route (i := (Z.node n,i)) hf.1 hn.le
  rcases le_total (0 : ℤ) ⌊s*r n⌋ with h | h
  · have hh := Int.natAbs_of_nonneg h
    exact hh ▸ And.intro he.xp he.yp
  · have hh : -((⌊s*r n⌋.natAbs : ℤ)) = ⌊s*r n⌋ := by omega
    exact hh ▸ And.intro he.xm he.ym
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_limit (i : Fin 3) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun n => A.route.slopeAt (Z.node n,i) ⌊s*r n⌋) U
      (𝓝 (B.velocity D (B.atRole A.p i))) := by
  have hx := close_real (Z.speedX i) Z.small
    ((Z.near_slope i hs).mono fun _ hn => hn.1)
  have hy := close_real (Z.speedY i) Z.small
    ((Z.near_slope i hs).mono fun _ hn => hn.2)
  exact hx.prodMk_nhds hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def neighbor (i : Fin 3) (s : ℝ) (n : ℕ) : B.Node :=
  A.route.point (Z.node n, i) ⌊s*r n⌋
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem neighbor_label (i : Fin 3) (s : ℝ) (n : ℕ) :
    B.atRole (Z.neighbor i s n) i = B.atRole (Z.node n) i :=
  A.route.point_label (Z.node n,i) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trajectory (i : Fin 3) (s : ℝ) :
    Tendsto (fun n => B.scaled (q n) (r n) (Z.neighbor i s n)) U
      (𝓝 (y+s • A.w i)) := by
  by_cases hs : s = 0
  · simpa [hs, neighbor, Routing.point_zero] using Z.atTarget
  apply (Z.atTarget.add ((floor_limit s Z.large).smul
    ((tendsto_const_nhds (x := (mesh L a)⁻¹)).smul (Z.step_limit i hs)))).congr'
  filter_upwards [Z.exceeds hs, Z.positive] with n hn hrn
  have hm := mesh_pos S
  have hk : (⌊s*r n⌋ : ℝ) ≠ 0 := by
    have hh : ⌊s*r n⌋ ≠ 0 := by omega
    exact_mod_cast hh
  ext <;> simp only [scaled, cellPoint, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, neighbor, Routing.slopeAt, Routing.atStep]
    <;> generalize (⌊s*r n⌋ : ℝ) = k at hk ⊢ <;> field_simp <;> ring
end Drawn
end Anchor
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteSample
section SourceFiniteRadius
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_self_nonneg (x : Vec) : 0 ≤ dot x x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_self_pos {x : Vec} (h : x ≠ 0) : 0 < dot x x := by
  by_contra! h'
  apply h
  unfold dot at h'
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_left_scale (s : ℝ) (x y : Vec) : dot (s • x) y = s * dot x y := by
  simp [dot]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_right_scale (s : ℝ) (x y : Vec) : dot x (s • y) = s * dot x y := by
  simp [dot]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rad (x : Vec) : ℝ := Real.sqrt (dot x x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rad_nonneg (x : Vec) : 0 ≤ rad x := Real.sqrt_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rad_sq (x : Vec) : rad x ^ 2 = dot x x :=
  Real.sq_sqrt (dot_self_nonneg x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rad_scale (s : ℝ) (x : Vec) : rad (s • x) = |s| * rad x := by
  rw [rad, dot_left_scale, dot_right_scale, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_le_rad (x : Vec) : l1 x ≤ 2*rad x := by
  have he : |x.1|^2 + |x.2|^2 = rad x^2 := by rw [rad_sq, sq_abs, sq_abs]; unfold dot; ring
  unfold l1
  exact add_le_add (by nlinarith only [he, sq_nonneg |x.2|, rad_nonneg x] : |x.1| ≤ rad x)
    (by nlinarith only [he, sq_nonneg |x.1|, rad_nonneg x] : |x.2| ≤ rad x)
    |>.trans (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rad_le_l1 (x : Vec) : rad x ≤ l1 x := by
  nlinarith only [rad_sq x, (le_abs_self _).trans (dot_bound x x), l1_nonneg x]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rad_zero : rad 0 = 0 := by simp [rad, dot]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tendsto_rad {ι : Type*} {F : Filter ι} {x : ι → Vec} {a : Vec}
    (hx : Tendsto x F (𝓝 a)) : Tendsto (fun n => rad (x n)) F (𝓝 (rad a)) :=
  (tendsto_dot hx hx).sqrt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem least_cost {α : Type*} (f : α → ℝ)
    (h : ∀ t, {x | f x ≤ t}.Finite) (E : α → Prop) (he : ∃ x, E x) :
    ∃ x, E x ∧ ∀ y, E y → f x ≤ f y := by
  obtain ⟨x,hx⟩ := he
  let W := (h (f x)).toFinset.filter E
  have mem (y : α) : y ∈ W ↔ f y ≤ f x ∧ E y := by simp [W]
  obtain ⟨z,hz,hh⟩ := W.exists_min_image f ⟨x,(mem _).mpr ⟨le_rfl,hx⟩⟩
  have hk := (mem z).mp hz
  refine ⟨z,hk.2, fun y hy => ?_⟩
  rcases le_total (f y) (f x) with hf | hf
  · exact hh y ((mem y).mpr ⟨hf,hy⟩)
  · exact hk.1.trans hf
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def radius (q : Index) (p : B.Node) : ℝ := rad (B.cellPoint p - indexReal q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_rad (q : Index) {t : ℝ} (ht : 0 < t) (p : B.Node) :
    rad (B.scaled q t p) = B.radius q p / t := by
  rw [scaled, rad_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem radius_box {q : Index} {t : ℝ} {p : B.Node} (h : B.radius q p ≤ t) :
    p.val ∈ box q ⌈2*t+2⌉₊ := by
  apply box_of_index
  rw [indexReal_sub]
  apply le_trans (l1_triangle _ (B.cellPoint p) _) (le_trans _ (Nat.le_ceil _))
  rw [← neg_sub (B.cellPoint p) _, l1_neg]
  have hr := l1_le_rad (B.cellPoint p - indexReal q)
  unfold radius at h
  linarith only [B.cell_error p, hr, h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_radius (q : Index) (t : ℝ) : {p | B.radius q p ≤ t}.Finite := by
  exact Set.Finite.of_injOn
    (fun p hp => B.radius_box (q := q) (t := t) (p := p) hp)
    Subtype.val_injective.injOn (Finset.finite_toSet (box q ⌈2*t+2⌉₊))
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteRadius
section SourceFiniteInward
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}
namespace Anchor
variable (A : Anchor B G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inward {y w : Vec} (hy : rad y ≤ 1) (hw : dot y w ≠ 0) :
    ∃ t : ℝ, rad (y+t • w) < 1 := by
  have hn : w ≠ 0 := by rintro rfl; simp [dot] at hw
  have hp := dot_self_pos hn
  have he (t : ℝ) : dot (y+t • w) (y+t • w) =
      dot y y + 2*t*dot y w + t^2*dot w w := by simp [dot]; ring
  let t := -(dot y w) / dot w w
  have hd : dot (y+t • w) (y+t • w) = dot y y - dot y w ^ 2 / dot w w := by
    rw [he]
    unfold t
    field_simp
    ring
  refine ⟨t,?_⟩
  have hh := sub_lt_self (dot y y) (div_pos (sq_pos_of_ne_zero hw) hp)
  nlinarith only [rad_nonneg y, hy, hh, hd, rad_sq y, rad_sq (y+t • w)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_orthogonal {y v w : Vec} (hd : det v w ≠ 0)
    (h : dot y v = 0) (k : dot y w = 0) : y = 0 := by
  have hh : y.1 * det v w = 0 := by
    unfold det
    unfold dot at h k
    linear_combination w.2 * h - v.2 * k
  have hk : y.2 * det v w = 0 := by
    unfold det
    unfold dot at h k
    linear_combination v.1 * k - w.1 * h
  exact Prod.ext ((mul_eq_zero.mp hh).resolve_right hd) ((mul_eq_zero.mp hk).resolve_right hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_inward {y : Vec} (hy : rad y ≤ 1) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ t u : ℝ, rad (y+t • A.w i) < 1 ∧ rad (y+u • A.w j) < 1 := by
  by_cases h : y = 0
  · exact ⟨0,1,by decide,0,0,by simp [h, rad_zero]⟩
  have hob {i j : Fin 3} (e : i ≠ j) (hi : dot y (A.w i) = 0) : dot y (A.w j) ≠ 0 :=
    fun hj => h (two_orthogonal (A.w_det e) hi hj)
  suffices ∃ i j : Fin 3, i ≠ j ∧ dot y (A.w i) ≠ 0 ∧ dot y (A.w j) ≠ 0 by
    obtain ⟨i,j,hij,hi,hj⟩ := this
    obtain ⟨t,ht⟩ := inward hy hi
    obtain ⟨u,hu⟩ := inward hy hj
    exact ⟨i,j,hij,t,u,ht,hu⟩
  by_cases h0 : dot y (A.w 0) = 0
  · exact ⟨1,2,by decide,hob (by decide) h0,hob (by decide) h0⟩
  by_cases h1 : dot y (A.w 1) = 0
  · exact ⟨0,2,by decide,h0,hob (by decide) h1⟩
  exact ⟨0,1,by decide,h0,h1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem displaced {y e : Vec} (hy : rad y ≤ 1) (he : e ≠ 0) :
    ∃ z : Vec, 0 < dot (z-y) e ∧ ∃ i j : Fin 3, i ≠ j ∧
      ∃ t u : ℝ, rad (z+t • A.w i) < 1 ∧ rad (z+u • A.w j) < 1 := by
  obtain ⟨i,j,hij,t,u,ht,hu⟩ := A.two_inward hy
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hlim : Tendsto (fun s : ℝ => y + s • e) (𝓝[>] 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hid.smul (tendsto_const_nhds (x := e)))
  obtain ⟨s,hp,hs,hk⟩ := (hpos.and
    (((tendsto_rad (hlim.add_const (t • A.w i))).eventually (gt_mem_nhds ht)).and
     ((tendsto_rad (hlim.add_const (u • A.w j))).eventually (gt_mem_nhds hu)))).exists
  refine ⟨_,?_,i,j,hij,t,u,hs,hk⟩
  rw [add_sub_cancel_left, dot_left_scale]
  exact mul_pos hp (dot_self_pos he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem standard : A.Prepared (fun _ => (0,0)) id := by
  refine ⟨U_le, ?_⟩
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  exact ((Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
    (RectMean.wide hm.1 hc C)).filter_mono U_le
variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_interior {x : ℕ → B.Node} {u : Vec} (hr : ∀ᶠ n in U, 0 < r n)
    (hx : Tendsto (fun n => B.scaled (q n) (r n) (x n)) U (𝓝 u)) (hu : rad u < 1) :
    ∀ᶠ n in U, B.radius (q n) (x n) < r n := by
  filter_upwards [hr, (tendsto_rad hx).eventually (gt_mem_nhds hu)] with n hn hk
  change rad (B.scaled (q n) (r n) (x n)) < 1 at hk
  rwa [B.scaled_rad _ hn, div_lt_one hn] at hk
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prepared.inward_witness (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    {y e : Vec} (hy : rad y ≤ 1) (he : e ≠ 0) :
    ∃ z : Vec, 0 < dot (z-y) e ∧ ∃ x u v : ℕ → B.Node,
      Tendsto (fun n => B.scaled (q n) (r n) (x n)) U (𝓝 z) ∧
      ∀ᶠ n in U, B.radius (q n) (u n) < r n ∧ B.radius (q n) (v n) < r n ∧
        ∃ i j : Fin 3, i ≠ j ∧ B.atRole (u n) i = B.atRole (x n) i ∧
          B.atRole (v n) j = B.atRole (x n) j := by
  obtain ⟨z,hz,i,j,hij,t,s,ht,hs⟩ := A.displaced hy he
  obtain ⟨Z⟩ := h.sample hr z
  refine ⟨z,hz,Z.node,Z.neighbor i t,Z.neighbor j s,Z.atTarget, ?_⟩
  filter_upwards [scaled_interior Z.positive (Z.trajectory i t) ht,
    scaled_interior Z.positive (Z.trajectory j s) hs] with n hu hv
  exact ⟨hu,hv,i,j,hij,Z.neighbor_label _ _ _,Z.neighbor_label _ _ _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inside_limit {p : ℕ → Vec} {f : ℕ → ℝ}
    (hf : Tendsto f U (𝓝 1)) (h : ∀ᶠ n in U, rad (p n) ≤ f n) :
    ∃ y, Tendsto p U (𝓝 y) ∧ rad y ≤ 1 := by
  have hh : ∀ᶠ n in U, l1 (p n) ≤ 4 := by
    filter_upwards [h, hf.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn hk
    change f n < 2 at hk
    linarith only [hn, hk, l1_le_rad (p n)]
  have he := vec_limit hh
  exact ⟨_,he,le_of_tendsto_of_tendsto (tendsto_rad he) hf h⟩
end Anchor
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteInward
section SourceFiniteRaw
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rawSize (p : B.Node) (n : ℕ) : ℝ := l1 (B.raw p n - B.raw B.center n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rawView (s : ℕ → ℝ) (p : B.Node) (n : ℕ) : Vec :=
  magnify (B.raw B.center n) (s n) (B.raw p n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_size (p : B.Node) : Tendsto (B.rawSize p) U (𝓝 0) := B.raw_close _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_nonneg (p : B.Node) (n : ℕ) : 0 ≤ B.rawSize p n := l1_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_pos {p : B.Node} (h : p ≠ B.center) : ∀ᶠ n in U, 0 < B.rawSize p n := by
  filter_upwards [B.distinct h] with n hn
  apply l1_pos
  intro he
  exact hn ((S.patch n).inj (B.z_mem _ n) (B.z_mem _ n) (sub_eq_zero.mp he))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_center (n) : B.rawSize B.center n = 0 := by
  simp [rawSize, l1_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_scaled (s : ℕ → ℝ) (p : B.Node) (n : ℕ) :
    B.rawView s p n = (s n)⁻¹ • (B.raw p n - B.raw B.center n) := by
  ext <;> simp [rawView, magnify, inv_mul_eq_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_norm {s : ℕ → ℝ} (p : B.Node) {n : ℕ} (h : 0 < s n) :
    l1 (B.rawView s p n) = B.rawSize p n / s n := by
  rw [raw_scaled, l1_scale, abs_of_pos (inv_pos.mpr h), inv_mul_eq_div]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_monotone {s : ℕ → ℝ} (hs : ∀ᶠ n in U, 0 < s n)
    {p q : B.Node} {u v : Vec}
    (hu : Tendsto (B.rawView s p) U (𝓝 u)) (hv : Tendsto (B.rawView s q) U (𝓝 v)) :
    0 ≤ dot (B.cellPoint q - B.cellPoint p) (v-u) := by
  rw [cellPoint, cellPoint, ← smul_sub, dot_left_scale]
  apply mul_nonneg (inv_pos.mpr (mesh_pos S)).le
  apply ge_of_tendsto (tendsto_dot (B.displacement p q) (hv.sub hu))
  filter_upwards [hs] with n hn
  rw [raw_scaled,raw_scaled,← smul_sub,sub_sub_sub_cancel_right,dot_right_scale]
  apply mul_nonneg (inv_pos.mpr hn).le
  exact le_trans (mul_nonneg (S.patch n).n_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) ((S.patch n).strong _ _
    ((S.patch n).horiz _ (B.z_mem p n)) ((S.patch n).horiz _ (B.z_mem q n)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def at_scale {α : Type*} (p : α → B.Node) (hp : Function.Injective p)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0)) (X : α → Vec)
    (hX : ∀ i, Tendsto (B.rawView s (p i)) U (𝓝 (X i))) :
    Blowup S (B.atRole ∘ p) X B.slope where
  scale := s
  positive := hs
  shrink := ht
  origin := B.raw B.center
  horiz n := (S.patch n).horiz _ (B.z_mem _ n)
  vert n := (S.patch n).loc_height (B.z_mem _ n)
  z := B.z ∘ p
  i := B.labelSeq
  site i := .of_forall fun _ => B.z_mem (p i) _
  label l := .of_forall fun _ => B.label_mem l _
  sepSite _ _ h := B.distinct (hp.ne h)
  sepLabel _ _ h := B.label_distinct h
  through i r := B.label_realized (p i,r)
  loc i := hX i
  slope i r := B.label_slope (p i) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raw_incidence {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0))
    {p q : B.Node} {u v : Vec}
    (hu : Tendsto (B.rawView s p) U (𝓝 u)) (hv : Tendsto (B.rawView s q) U (𝓝 v))
    {i j : Fin 3} (hij : B.atRole p i = B.atRole q j) :
    v.2 - u.2 = B.slope (B.atRole p i) * (v.1 - u.1) := by
  let W := {x : B.Node // x = p ∨ x = q}
  let X := fun x : B.Node => limit (B.rawView s x)
  have he {x : B.Node} {w : Vec} (h : Tendsto (B.rawView s x) U (𝓝 w)) : X x = w :=
    h.limUnder_eq
  have hh (x : W) : Tendsto (B.rawView s x.val) U (𝓝 (X x.val)) := by
    rcases x.2 with hx | hx
    · rw [hx,he hu]
      exact hu
    · rw [hx,he hv]
      exact hv
  let Y := B.at_scale (@Subtype.val _ (fun x => x = p ∨ x = q))
    Subtype.val_injective s hs ht (X ∘ Subtype.val) hh
  rw [← he hu, ← he hv]
  exact Y.incidence (s := ⟨p,.inl rfl⟩) (t := ⟨q,.inr rfl⟩) (r := i) (q := j) hij
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rawScale (p : B.Node) (n : ℕ) : ℝ :=
  if 0 < B.rawSize p n then B.rawSize p n else 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rawScale_pos (p : B.Node) (n : ℕ) : 0 < B.rawScale p n := by
  unfold rawScale
  split <;> first | assumption | norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rawScale_eq {p : B.Node} (h : p ≠ B.center) :
    ∀ᶠ n in U, B.rawScale p n = B.rawSize p n :=
  (B.raw_pos h).mono fun _ hn => if_pos hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rawScale_zero {p : B.Node} (h : p ≠ B.center) :
    Tendsto (B.rawScale p) U (𝓝 0) :=
  (B.raw_size p).congr' ((B.rawScale_eq h).mono fun _ hn => hn.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def direction (p : B.Node) : Vec := limit (B.rawView (B.rawScale p) p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_unit {p : B.Node} (hp : p ≠ B.center) :
    ∀ᶠ n in U, l1 (B.rawView (B.rawScale p) p n) = 1 := by
  filter_upwards [B.rawScale_eq hp] with n hn
  rw [B.raw_norm _ (B.rawScale_pos p n), ← hn, div_self (B.rawScale_pos p n).ne']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_limit {p : B.Node} (hp : p ≠ B.center) :
    Tendsto (B.rawView (B.rawScale p) p) U (𝓝 (B.direction p)) :=
  vec_limit ((B.direction_unit hp).mono fun _ hn => hn.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_norm {p : B.Node} (hp : p ≠ B.center) : l1 (B.direction p) = 1 :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 (B.direction_limit hp))
    tendsto_const_nhds (B.direction_unit hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem direction_ne {p : B.Node} (hp : p ≠ B.center) : B.direction p ≠ 0 := by
  intro h
  have hh := B.direction_norm hp
  rw [h, l1_zero] at hh
  exact zero_ne_one hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def controlled (q p : B.Node) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, B.rawSize p n ≤ C * B.rawSize q n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem center_controlled (q : B.Node) : B.controlled q B.center :=
  ⟨1,one_pos,.of_forall fun n => by rw [B.raw_center,one_mul]; exact B.raw_nonneg q n⟩

end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteRaw
end
end
