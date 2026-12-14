import Mathlib
import Conjectures.Erdos.P52.Part007
import Conjectures.Erdos.P52.Part008

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

def localize {I : Type} (q : Tariff Grid) (v : I → Grid) (x : Grid) : Tariff I :=
  q.pull (fun a => x + v a)

def Work {I : Type} (q : Tariff Grid) (v : I → Grid) (n : ℕ) (T : Pack I) :=
  ∑ i : Box n, (localize q v (atGrid i)).cost T

def tight (q : Tariff Grid) (F : Grid →+ E) (R B : ℝ) : Prop :=
  ∀ y, size y ≤ R → ∀ z, size z ≤ R → dist (F y) (F z) ≤ q.gap y z + B

variable {A : ℝ} {L : Finset (E × E)} {q : Tariff Grid}

set_option maxHeartbeats 4000000 in
lemma accumulation
    (u : ∀ x, size x ≤ 2 * n → p.cost T ≤ (localize q v x).cost T + 1 +
      A * ∑ a ∈ L, (dist (F (v a.1)) (F (v a.2)) - (localize q v x).gap a.1 a.2))
    (hA : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 ≤ B) (w : tight q F (2*n+M) B)
    (bounds : ∀ a ∈ L, size (v a.1) ≤ M ∧ size (v a.2) ≤ M) :
    (n:ℝ)^2 * (p.cost T - 1) ≤ Work q v n T +
       (A * ∑ a ∈ L, size (v a.2 - v a.1)) * (n * (2*B)) := by
  obtain ⟨K,kg⟩ := covers (2*n+M)
  have k : K.Nonempty := ⟨0,(kg _).mpr (by simp [size]; positivity)⟩
  have y (z : Grid) (hz : size z ≤ M) (i : Box n) : atGrid i + z ∈ K :=
    (kg _).mpr ((size_add ..).trans (add_le_add (size_index i) hz))
  have a (l : E × E) (hl : l ∈ L) := drift (g:=id) (p:=q) (F:=F) k hb
    (fun y hy z hz => w y ((kg _).mp hy) z ((kg _).mp hz))
    (v l.1) (v l.2) n (y _ (bounds _ hl).1) (y _ (bounds _ hl).2)
  have c := Finset.sum_le_sum a
  rw [← Finset.sum_mul] at c
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => u _ (size_index (n:=n) i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm
    (s:=Finset.univ) (t:=L)] at b
  simp only [localize,Tariff.pull_gap,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Box,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at b
  simp only [id_eq,Box] at c
  unfold Work localize
  linarith only [b,mul_le_mul_of_nonneg_left c hA]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

structure Net (p : Tariff E) (T : Pack E) where
  F : Grid →+ E
  v : E → Grid
  tests : Finset (Pack E)
  δ : ℝ
  M : ℝ
  C : ℝ
  pos : 0 < δ
  one : 1 ≤ M
  nn : 0 ≤ C
  lip : ∀ x, ‖F x‖ ≤ M * size x
  rad : ∀ W ∈ tests, ∀ a ∈ W.rangeSet, size (v a) ≤ M
  mod : ∀ W ∈ tests, W.modulus ≤ M
  close : ∀ W ∈ tests, (p.pull (F ∘ v)).cost W + δ ≤ p.cost W + 1
  force (q : Tariff Grid) (n : ℕ) (B : ℝ) : 0 ≤ B → tight q F (2*n+M) B →
    (∀ x, size x ≤ 2 * n → ∀ W ∈ tests, (localize q v x).cost W ≤ (p.pull (F ∘ v)).cost W + δ) →
    (n:ℝ)^2 * (p.cost T - 1) ≤ Work q v n T + C * (n * (2*B))

set_option maxHeartbeats 4000000 in
lemma lattice_norm (F : Grid →+ E) (x : Grid) :
    ‖F x‖ ≤ (‖F (1,0)‖ + ‖F (0,1)‖) * size x := by
  have e : F x = x.1 • F (1,0) + x.2 • F (0,1) := by
    rw [← map_zsmul,← map_zsmul,← map_add]
    congr 1
    ext <;> simp
  rw [e]
  apply (norm_add_le ..).trans
  simp only [← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,size]
  nlinarith only [mul_nonneg (norm_nonneg (F (1,0))) (abs_nonneg (x.2:ℝ)),
    mul_nonneg (norm_nonneg (F (0,1))) (abs_nonneg (x.1:ℝ))]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

def Fine (E : Type) [NormedAddCommGroup E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (F : Grid →+ E) (v : E → Grid), ∀ a, dist (F (v a)) a ≤ ε

set_option maxHeartbeats 4000000 in
lemma rounded (a : ℝ) (hc : 0 < C) : ∃ z : ℤ, |(z:ℝ)*C-a| ≤ C := by
  refine ⟨⌊a/C⌋,?_⟩
  have u := (le_div_iff₀ hc).mp (Int.floor_le (a/C))
  have w := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (a/C))
  apply abs_le.mpr
  constructor <;> linarith

def frame (a b : E) : Grid →+ E where
  toFun x := (x.1:ℝ) • a + (x.2:ℝ) • b
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Int.cast_add,add_smul]; abel

set_option maxHeartbeats 4000000 in
lemma fine (d : Stage) : Fine d.E := by
  intro ε he
  let c := ε / (1 + ‖d.offset‖)
  have hc : 0 < c := by unfold c; positivity
  let F := frame (c • d.axis) (c • d.offset)
  suffices h : ∀ a, ∃ z, dist (F z) a ≤ ε by
    choose v hv using h
    exact ⟨F,v,hv⟩
  intro a
  obtain ⟨s,t,rfl⟩ := d.spans a
  obtain ⟨x,hx⟩ := rounded s hc
  obtain ⟨y,hy⟩ := rounded t hc
  refine ⟨(x,y),?_⟩
  have w : F (x,y) - (s • d.axis + t • d.offset) =
      ((x:ℝ)*c-s) • d.axis + ((y:ℝ)*c-t) • d.offset := by
    simp only [F,frame,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_smul,sub_smul]
    abel
  rw [dist_eq_norm,w]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,d.unit,mul_one]
  apply (add_le_add hx (mul_le_mul_of_nonneg_right hy (norm_nonneg _))).trans_eq
  rw [show c + c*‖d.offset‖ = c*(1 + ‖d.offset‖) by ring]
  exact div_mul_cancel₀ _ (by positivity : (1 + ‖d.offset‖) ≠ 0)

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

set_option maxHeartbeats 4000000 in
lemma small (c t : ℝ) (ht : 0 < t) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c*ε ≤ t := by
  let ε := min 1 (t/(|c|+1))
  have g : 0 < ε := by unfold ε; positivity
  have f : ε ≤ t/(|c|+1) := min_le_right _ _
  have b := (le_div_iff₀ (by positivity : 0 < |c|+1)).mp f
  refine ⟨ε,g,min_le_left _ _,?_⟩
  linarith only [b,mul_le_mul_of_nonneg_right (le_abs_self c) g.le,g]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma rounded_tests (hp : Least p) (he : Fine E) (T : Pack E) (U : Finset (Pack E)) :
    ∃ (F : Grid →+ E) (v : E → Grid) (D : Finset (Pack E)) (L : Finset (E × E)) (δ A : ℝ),
    0 < δ ∧ 0 ≤ A ∧ U ⊆ D ∧
    (∀ W ∈ D, (p.pull (F ∘ v)).cost W + δ ≤ p.cost W + 1) ∧
    ∀ q : Tariff E, (∀ W ∈ D, q.cost W ≤ (p.pull (F ∘ v)).cost W + δ) →
      p.cost T ≤ q.cost T + 1 +
       A * ∑ a ∈ L, (dist (F (v a.1)) (F (v a.2)) - q.gap a.1 a.2) := by
  obtain ⟨D,L,d,A,hd,hA,test⟩ := hp.deficits T (by norm_num : (0:ℝ)<1/2)
  let W := D ∪ U
  let c := ∑ V ∈ W, V.modulus
  have hc : 0 ≤ c := Finset.sum_nonneg fun V _ => V.modulus_nn
  let δ := min d 1 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,hε,_,a⟩ := small (c+2*A*L.card) δ hδ
  have b : 0 ≤ 2*A*L.card*ε := by positivity
  have f : 0 ≤ c * ε := by positivity
  obtain ⟨F,v,hv⟩ := he _ hε
  have k (V : Pack E) (l : V ∈ W) : (p.pull (F ∘ v)).cost V + δ ≤ p.cost V + min d 1 := by
    have z := p.motion V id (F ∘ v) (δ:=ε)
      (fun i _ => by rw [hp.metric,dist_comm];exact hv _)
    rw [Tariff.pull_id] at z
    have y : V.modulus ≤ c := Finset.single_le_sum (f:=Pack.modulus)
      (fun s _ => s.modulus_nn) l
    unfold δ at *
    linarith only [mul_le_mul_of_nonneg_right y hε.le,z,a,b]
  refine ⟨F,v,W,L,δ,A,hδ,hA,Finset.subset_union_right,fun V hV =>
    (k V hV).trans (add_le_add le_rfl (min_le_right _ _)),?_⟩
  intro q H
  have z := test q fun V hV => by
    have s : V ∈ W := Finset.mem_union_left _ hV
    exact ((H V s).trans (k _ s)).trans (add_le_add le_rfl (min_le_left _ _))
  have y (l : E × E) : dist l.1 l.2 - q.gap l.1 l.2 ≤
      dist (F (v l.1)) (F (v l.2)) - q.gap l.1 l.2 + 2*ε := by
    have u := dist_triangle l.1 (F (v l.1)) l.2
    rw [dist_comm l.1 (F _)] at u
    linarith only [u,dist_triangle (F (v l.1)) (F (v l.2)) l.2,hv l.1,hv l.2]
  have e := Finset.sum_le_sum (s:=L) fun l _ => y l
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at e
  unfold δ at a
  linarith only [a,f,min_le_right d 1,z,mul_le_mul_of_nonneg_left e hA]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

set_option maxHeartbeats 4000000 in
lemma net (hp : Least p) (he : Fine E) (T : Pack E) (U : Finset (Pack E)) :
    ∃ d : Net p T, U ⊆ d.tests := by
  obtain ⟨F,v,D,L,δ,A,hδ,hA,ud,f,k⟩ := rounded_tests hp he T U
  have r : ∀ᶠ M : ℝ in atTop, ∀ W ∈ D, ∀ a ∈ W.rangeSet, size (v a) ≤ M :=
    (eventually_all_finset _).mpr fun W _ => (eventually_all_finset _).mpr
      fun _ _ => eventually_ge_atTop _
  have m : ∀ᶠ M : ℝ in atTop, ∀ W ∈ D, W.modulus ≤ M :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have b : ∀ᶠ M : ℝ in atTop, ∀ a ∈ L, size (v a.1) ≤ M ∧ size (v a.2) ≤ M :=
    (eventually_all_finset _).mpr fun _ _ =>
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  obtain ⟨M,⟨⟨⟨hr,hm⟩,hb⟩,hu⟩,hl⟩ :=
    ((((r.and m).and b).and (eventually_ge_atTop 1)).and
      (eventually_ge_atTop (‖F (1,0)‖ + ‖F (0,1)‖))).exists
  let C := A * ∑ a ∈ L, size (v a.2 - v a.1)
  have hc : 0 ≤ C := mul_nonneg hA (Finset.sum_nonneg fun _ _ => size_nn _)
  refine ⟨⟨F,v,D,δ,M,C,hδ,hu,hc,fun x => (lattice_norm F x).trans
    (mul_le_mul_of_nonneg_right hl (size_nn _)),hr,hm,f,?_⟩,ud⟩
  intro q n B hB w e
  exact accumulation (fun x hx => k _ (e x hx)) hA (zero_le_one.trans hu) hB w hb

end
end Ledger.Smooth
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

set_option maxHeartbeats 4000000 in
lemma Least.line_width (h : Least p) (u z : E) (L : Finset ℝ) (ne : L.Nonempty)
    (r : ∀ t ∈ L, a ≤ t ∧ t ≤ b) :
    p.width (L.image fun t => t • u + z) ≤ (b-a)*‖u‖ := by
  induction L using Finset.induction_on_max generalizing b with
  | empty => simp at ne
  | insert t L hu ih =>
    have ht := r t (Finset.mem_insert_self ..)
    rw [Finset.image_insert]
    rcases L.eq_empty_or_nonempty with g|g
    · rw [g,Finset.image_empty]
      change p.width {t • u + z} ≤ _
      rw [p.width_one]
      exact mul_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) (norm_nonneg _)
    let c := L.max' g
    have l : c ∈ L := L.max'_mem g
    have e := ih (b:=c) g (fun v hv =>
      ⟨(r v (Finset.mem_insert_of_mem hv)).1,L.le_max' _ hv⟩)
    apply (p.attach (Finset.mem_image_of_mem _ l) _).trans
    rw [h.metric,dist_add_right,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hu _ l).le)]
    linarith only [e,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)]

set_option maxHeartbeats 4000000 in
lemma Least.rectangle_width (h : Least p) (u v z : E) (ne : D.Nonempty)
    (r : ∀ x ∈ D, ∃ s t : ℝ, |s| ≤ a ∧ |t| ≤ b ∧ s • u + t • v = x-z) :
    p.width D ≤ (2*a)*‖u‖ + (2*b)*‖v‖ := by
  choose s t l m e using fun x : ↥D => r _ x.property
  let _ := ne.to_subtype
  let U := Finset.univ.image s
  let V := Finset.univ.image t
  have f : U.Nonempty := Finset.univ_nonempty.image _
  have g : V.Nonempty := Finset.univ_nonempty.image _
  have w := h.line_width u z U (a:=-a) (b:=a) f (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact abs_le.mp (l x))
  have y := h.line_width v 0 V (a:=-b) (b:=b) g (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact abs_le.mp (m x))
  rw [show a - -a = 2*a by ring] at w
  rw [show b - -b = 2*b by ring] at y
  refine le_trans (h.sum_width ne ?_) (add_le_add w y)
  intro x hx
  let i : ↥D := ⟨x,hx⟩
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem s (Finset.mem_univ i)),
    _,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem t (Finset.mem_univ i)),?_⟩
  have k : s i • u + t i • v = x-z := e i
  rw [add_zero,add_right_comm,k,sub_add_cancel]

end
end Ledger
end

section
namespace Ledger.Stage
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

variable (d : Stage)

set_option maxHeartbeats 4000000 in
lemma finite_plane : FiniteDimensional ℝ d.E := by
  let f : (ℝ × ℝ) →ₗ[ℝ] d.E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight d.axis + (LinearMap.snd ℝ ℝ ℝ).smulRight d.offset
  exact FiniteDimensional.of_surjective f fun x => by
    obtain ⟨s,t,w⟩ := d.spans x
    exact ⟨(s,t),w⟩

set_option maxHeartbeats 4000000 in
lemma coordinates (s t : ℝ) :
    |t| ≤ ‖s • d.axis + t • d.offset‖ ∧
    |s| ≤ (1+‖d.offset‖) * ‖s • d.axis + t • d.offset‖ := by
  have e : |t| ≤ ‖s • d.axis + t • d.offset‖ := by
    by_cases h : t=0
    · rw [h,abs_zero]; exact norm_nonneg _
    have g : s • d.axis + t • d.offset = t • (d.offset + (s/t) • d.axis) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ h,add_comm]
    rw [g,norm_smul,Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (d.sep _)
  refine ⟨e,?_⟩
  have a := norm_sub_le (s • d.axis + t • d.offset) (t • d.offset)
  rw [add_sub_cancel_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,d.unit] at a
  linarith only [a,mul_le_mul_of_nonneg_right e (norm_nonneg d.offset)]

def panelFactor := 2 + 4 * ‖d.offset‖

set_option maxHeartbeats 4000000 in
lemma factor_pos : 0 < d.panelFactor := by unfold panelFactor; positivity

set_option maxHeartbeats 4000000 in
lemma small_panel {p : Tariff d.E} (h : Least p) {D : Finset d.E} {z : d.E}
    (ne : D.Nonempty) (k : ∀ x ∈ D, dist x z ≤ R) :
    p.width D ≤ d.panelFactor * R := by
  have b (x : d.E) (hx : x ∈ D) : ∃ s t : ℝ, |s| ≤ (1+‖d.offset‖)*R ∧
      |t| ≤ R ∧ s • d.axis + t • d.offset = x-z := by
    obtain ⟨s,t,e⟩ := d.spans (x-z)
    have a := d.coordinates s t
    rw [e,← dist_eq_norm] at a
    exact ⟨s,t,a.2.trans (mul_le_mul_of_nonneg_left (k _ hx) (by positivity)),a.1.trans (k _ hx),e⟩
  apply (h.rectangle_width d.axis d.offset z ne b).trans_eq
  rw [d.unit,panelFactor]
  ring

end
end Ledger.Stage
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

structure Samples (E : Type) [NormedAddCommGroup E] (B ε : ℝ) where
  points : Finset E
  take : E → E
  mem : ∀ x, take x ∈ points
  close : ∀ x, ‖x‖ ≤ B → dist (take x) x ≤ ε

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma Samples.live (s : Samples E R ε) : s.points.Nonempty := ⟨_,s.mem 0⟩

set_option maxHeartbeats 4000000 in
lemma Stage.samples (d : Stage) (R : ℝ) (e : 0 < ε) : Nonempty (Samples d.E R ε) := by
  let : FiniteDimensional ℝ d.E := d.finite_plane
  let : ProperSpace d.E := FiniteDimensional.proper ℝ d.E
  obtain ⟨V,f,u⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:d.E) R).totallyBounded ε e
  let L := insert (0 : d.E) f.toFinset
  have t (x : d.E) : ∃ y ∈ L, ‖x‖ ≤ R → dist y x ≤ ε := by
    by_cases hx : ‖x‖ ≤ R
    · obtain ⟨z,h⟩ := Set.mem_iUnion.mp (u (show x ∈ Metric.closedBall (0:d.E) R by simpa using hx))
      obtain ⟨hz,b⟩ := Set.mem_iUnion.mp h
      refine ⟨z,Finset.mem_insert_of_mem (f.mem_toFinset.mpr hz),fun _ => ?_⟩
      rw [dist_comm]
      exact (Metric.mem_ball.mp b).le
    exact ⟨0,Finset.mem_insert_self ..,fun h => (hx h).elim⟩
  choose s hs k using t
  exact ⟨⟨L,s,hs,k⟩⟩

end
end Ledger
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}

namespace Net

def cloud (d : Net p T) (r : ℕ) := d.M * (d.M + 4*r) + 1
def rim (d : Net p T) (m r : ℕ) := (d.M + 4*r)*m

set_option maxHeartbeats 4000000 in
lemma positive (d : Net p T) : 0 < d.M := zero_lt_one.trans_le d.one
set_option maxHeartbeats 4000000 in
lemma cloud_pos (d : Net p T) (r : ℕ) : 0 < d.cloud r := by
  have := d.positive
  unfold cloud
  positivity

def Wide (d : Net p T) (r : ℕ) := 0 < r ∧ d.M*(4*d.M^2*d.cloud r/r^2) ≤ d.δ/2

set_option maxHeartbeats 4000000 in
lemma wide (d : Net p T) : ∃ r, d.Wide r := by
  have h := half_pos d.pos
  let C := d.M * (4*d.M^2*(d.M * (d.M+4)+1))
  obtain ⟨r,k⟩ := exists_nat_gt (max 1 (C / (d.δ/2)))
  have f := (le_max_left _ _).trans k.le
  have u : (0:ℝ) < r := zero_lt_one.trans_le f
  have b := (div_lt_iff₀ h).mp ((le_max_right ..).trans_lt k)
  have a := d.positive
  refine ⟨r,by exact_mod_cast u,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (r:ℝ)^2)]
  calc
    _ ≤ d.M*(4*d.M^2*((d.M * (d.M+4)+1)*r)) := by
      gcongr
      unfold cloud
      nlinarith only [f,mul_le_mul_of_nonneg_left f (sq_nonneg d.M)]
    _ = C*r := by unfold C; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right b.le u.le]

structure Chart (d : Net p T) (q : Tariff Grid) (m : ℕ) (R : ℝ) : Prop where
  metric (x y : Grid) : size x ≤ R → size y ≤ R →
    |m * q.gap x y - dist (d.F x) (d.F y)| ≤ m
  long (x : Grid) : size x + d.M*m ≤ R → ∀ W ∈ d.tests,
    (q.pull (fun i => x + m • d.v i)).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ/2

set_option maxHeartbeats 4000000 in
lemma Chart.near (e : d.Chart q m R) (hm : 0 < m)
    {x y : Grid} (hx : size x ≤ R) (hy : size y ≤ R) (b : size (x-y) ≤ d.rim m r) :
    q.gap x y ≤ d.cloud r := by
  have w := (abs_le.mp (e.metric x y hx hy)).2
  rw [dist_eq_norm,← map_sub] at w
  have a := (d.lip _).trans (mul_le_mul_of_nonneg_left b d.positive.le)
  unfold rim at a
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < m)).mp
  unfold cloud
  linarith only [a,w]
end Net

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

set_option maxHeartbeats 4000000 in
lemma rim_nonneg (d : Net p T) (r m : ℕ) : 0 ≤ d.rim m r := by
  have := d.positive
  unfold rim
  positivity

include e hm in
set_option maxHeartbeats 4000000 in
lemma Chart.step (x u : Grid) (hx : size x + d.rim m r ≤ R) (hu : size u ≤ d.M*m)
    (j : Toss m (r*m)) : q.gap (x+u+noise j) x ≤ d.cloud r := by
  have n := size_noise j
  push_cast at n
  have v : size (u + noise j) ≤ d.rim m r := by
    unfold rim
    linarith only [hu,n,size_add u (noise j)]
  rw [add_assoc]
  apply e.near hm _ _ (r:=r)
  · rw [add_sub_cancel_left]
    exact v
  · exact (size_add ..).trans ((add_le_add le_rfl v).trans hx)
  exact (le_add_of_nonneg_right (d.rim_nonneg r m)).trans hx

include e hm in
set_option maxHeartbeats 4000000 in
lemma Chart.moves (x u : Grid) (hx : size x + d.rim m r ≤ R) (hu : size u ≤ d.M)
    (j : Toss m (r*m)) :
    q.gap (move x u j) x ≤ d.cloud r ∧ q.gap (jump x u j) x ≤ d.cloud r := by
  have b : d.M ≤ d.M*m := le_mul_of_one_le_right d.positive.le (by exact_mod_cast hm)
  refine ⟨e.step hm x u hx (hu.trans b) j,?_⟩
  unfold jump
  split
  · apply e.step hm x (m • u) hx _ j
    rw [size_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  simpa using e.step hm x 0 hx (by simpa [size] using d.positive.le.trans b) j

include e in
set_option maxHeartbeats 4000000 in
lemma Chart.shift (x : Grid) (hx : size x + d.rim m r ≤ R) (W : Pack E) (hW : W ∈ d.tests)
    (j : Toss m (r*m)) :
    (q.pull (fun a => x + m • d.v a + noise j)).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ/2 := by
  have b : size (x + noise j) + d.M*m ≤ R := by
    have n := size_noise j
    push_cast at n
    unfold rim at hx
    linarith only [hx,n,size_add x (noise j)]
  simp only [add_right_comm x (m • d.v _) (noise j)]
  exact e.long _ b _ hW

end
end Ledger.Smooth.Net
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

def placing (w : Tariff (Toss m (r*m) → Grid)) := w.pull (blurred m r id)
def boost (m : ℕ) (q : Tariff Grid) := q.scale m (by positivity)

include h hr hm e in
set_option maxHeartbeats 4000000 in
lemma Chart.fine_cost (x : Grid) (hx : size x + d.rim m r ≤ R)
    (W : Pack E) (hW : W ∈ d.tests) :
    (localize (boost m (placing w)) d.v x).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ := by
  have a := transfer (g:=id) h hr.1 hm x x d.v W (d.rad W hW) (e.shift x hx W hW)
    (d.cloud_pos r).le
    (fun i k j => (e.moves hm x _ hx (d.rad _ hW i k) j).1)
    (fun i k j => (e.moves hm x _ hx (d.rad _ hW i k) j).2)
  have v := (mul_le_mul_of_nonneg_right (d.mod _ hW)
    (show 0 ≤ 4*d.M^2*d.cloud r/r^2 by have := d.cloud_pos r; positivity)).trans hr.2
  change (m:ℝ) * ((w.pull (blurred m r id)).pull (fun i => x + d.v i)).cost W ≤ _
  rw [Tariff.pull_twice]
  refine a.trans ?_
  linarith only [v]

include h hm e in
set_option maxHeartbeats 4000000 in
lemma Chart.point (ht : 0 < r) (x : Grid) (hx : size x + 4*(r*m:ℝ) ≤ R) :
    w.gap (blurred m r id x) (fixed _ x) ≤ d.cloud r := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero r := ⟨ht.ne'⟩
  apply h.stationary
  intro j
  have u := size_noise j
  push_cast at u
  have a := d.positive
  change q.gap (x+noise j) x ≤ _
  apply e.near hm ((size_add ..).trans ((add_le_add le_rfl u).trans hx))
    ((le_add_of_nonneg_right (by positivity)).trans hx)
  rw [add_sub_cancel_left,rim]
  linarith only [u,mul_nonneg a.le (Nat.cast_nonneg (α:=ℝ) m)]

end
end Ledger.Smooth.Net
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}

def Window (p : Tariff S) (D : Finset (Menu S)) (δ : ℝ) (q : Tariff S) :=
  ∀ A ∈ D, |q A - p A| ≤ δ

def around (p : Tariff S) : Filter (Tariff S) where
  sets := {s | ∃ (D : Finset (Menu S)) (δ : ℝ), 0 < δ ∧ ∀ q, Window p D δ q → q ∈ s}
  univ_sets := ⟨∅,1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨D,t,h,g⟩ e
    exact ⟨D,t,h,fun q k => e (g q k)⟩
  inter_sets := by
    rintro _ _ ⟨D,t,h,g⟩ ⟨C,u,w,b⟩
    exact ⟨D ∪ C,min t u,lt_min h w,fun q k =>
      ⟨g q fun A a => (k A (Finset.mem_union_left _ a)).trans (min_le_left ..),
       b q fun A a => (k A (Finset.mem_union_right _ a)).trans (min_le_right ..)⟩⟩

set_option maxHeartbeats 4000000 in
lemma finite_window (h : ∀ᶠ q in around p, V q) :
    ∃ (D : Finset (Menu S)) (δ : ℝ), 0 < δ ∧ ∀ q, Window p D δ q → V q := h

set_option maxHeartbeats 4000000 in
lemma around_self (h : ∀ᶠ q in around p, V q) : V p := by
  obtain ⟨_,_,w,k⟩ := finite_window h
  exact k p (fun A _ => by rw [sub_self,abs_zero];exact w.le)

set_option maxHeartbeats 4000000 in
lemma approaching (p : Tariff S) : Approaches id (around p) p := by
  intro A
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨{A},ε/2,half_pos he,fun q h => ?_⟩
  change dist (q A) (p A) < ε
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h A (Finset.mem_singleton_self _)) (half_lt_self he)

set_option maxHeartbeats 4000000 in
lemma around_all {α : Type*} [Finite α] {w : Tariff S → α → Prop}
    (h : ∀ a, ∀ᶠ q in around p, w q a) :
    ∀ᶠ q in around p, ∀ a, w q a := eventually_all.mpr h

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}

set_option maxHeartbeats 4000000 in
lemma around_cost (p : Tariff S) (D : Finset S) (hd : D.Nonempty) (W : Pack I) (he : 0 < ε) :
    ∀ᶠ q in around p, ∀ f : I → S, (∀ i ∈ W.rangeSet, f i ∈ D) →
      (q.pull f).cost W ≤ (p.pull f).cost W + ε := by
  let a : ↥D := ⟨_,hd.choose_spec⟩
  let lift := fun (v : ↥W.rangeSet → ↥D) (i : I) =>
    (if h : i ∈ W.rangeSet then v ⟨i,h⟩ else a).val
  have h : ∀ᶠ q in around p, ∀ v, (q.pull (lift v)).cost W ≤ (p.pull (lift v)).cost W + ε := by
    apply eventually_all.mpr
    intro v
    exact ((((approaching p).pull (lift v)).cost W).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ he)))
  filter_upwards [h] with q hq
  intro f g
  let v := fun i : ↥W.rangeSet => (⟨f i,g _ i.property⟩ : ↥D)
  have u (s : Tariff S) : (s.pull f).cost W = (s.pull (lift v)).cost W := by
    apply Tariff.pull_same
    intro i hi
    simp [lift,v,hi]
  rw [u p,u q]
  exact hq v

set_option maxHeartbeats 4000000 in
lemma around_gap (p : Tariff S) (D : Finset S) (he : 0 < ε) :
    ∀ᶠ q in around p, ∀ x ∈ D, ∀ y ∈ D, |q.gap x y - p.gap x y| ≤ ε := by
  refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
  filter_upwards [Metric.tendsto_nhds.mp ((approaching p).gap x y) ε he] with q hq
  rw [Real.dist_eq] at hq
  exact hq.le

set_option maxHeartbeats 4000000 in
lemma around_width (p : Tariff S) (D : Finset S) (he : 0 < ε) :
    ∀ᶠ q in around p, q.width D ≤ p.width D + ε :=
  ((approaching p).width D).eventually (ge_mem_nhds (lt_add_of_pos_right _ he))

end
end Ledger
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}

def loc (d : Net p T) (j : ℕ) (x : Grid) := (j:ℝ)⁻¹ • d.F x

set_option maxHeartbeats 4000000 in
lemma loc_add (d : Net p T) (j : ℕ) (x y : Grid) : d.loc j (x+y) = d.loc j x + d.loc j y :=
  by simp [loc,smul_add]

set_option maxHeartbeats 4000000 in
lemma loc_norm (d : Net p T) (hj : 0 < j) (x : Grid) :
    (j:ℝ) * ‖d.loc j x‖ ≤ d.M * size x := by
  rw [loc,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_inv_cancel_left₀ (by positivity)]
  exact d.lip _

set_option maxHeartbeats 4000000 in
lemma loc_dist (d : Net p T) (hj : 0 < j) (x y : Grid) :
    (j:ℝ) * dist (d.loc j x) (d.loc j y) = dist (d.F x) (d.F y) := by
  rw [loc,loc,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_inv_cancel_left₀ (by positivity),dist_eq_norm]

set_option maxHeartbeats 4000000 in
lemma zoom (d : Net p T) (hm : 0 < m) (x : Grid) :
    d.loc (a*m) (m • x) = (a:ℝ)⁻¹ • d.F x := by
  rw [loc,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul]
  congr 1
  field_simp

set_option maxHeartbeats 4000000 in
lemma cost_ref (hp : Least p) (d : Net p T) (ha : 0 < a) (hm : 0 < m) (x : Grid) (W : Pack E) :
    (a:ℝ) * (p.pull (fun i => d.loc (a*m) (x + m • d.v i))).cost W =
      (p.pull (d.F ∘ d.v)).cost W := by
  have f : (fun i => d.loc (a*m) (x + m • d.v i)) =
      fun i => (a:ℝ)⁻¹ • (d.F ∘ d.v) i + d.loc (a*m) x := by
    ext i
    rw [loc_add,zoom _ hm,add_comm]
    rfl
  rw [f,hp.metric.translate,hp.cost _ (by positivity : 0 < (a:ℝ)⁻¹),
    mul_inv_cancel_left₀ (by positivity)]

end
end Ledger.Smooth.Net
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}

set_option maxHeartbeats 4000000 in
lemma gap_change (w : Tariff S) (x y u v : S) :
    |w.gap x y - w.gap u v| ≤ w.gap x u + w.gap y v := by
  apply abs_le.mpr
  constructor
  · linarith only [w.gap_triangle u x v,w.gap_triangle x y v,w.gap_swap x u]
  linarith only [w.gap_triangle x u y,w.gap_triangle u v y,w.gap_swap y v]

structure Safe (d : Net p T) (ε : ℝ) : Prop where
  pos : 0 < ε
  dist : 5 * ε ≤ 1
  cost : (2 * d.M + 1) * ε ≤ d.δ/2

set_option maxHeartbeats 4000000 in
lemma safe (d : Net p T) : ∃ ε, d.Safe ε := by
  obtain ⟨ε,u,_,b⟩ := small (2*d.M+1) _ (half_pos d.pos)
  have := d.positive
  refine ⟨min ε (1/5),by positivity,?_,?_⟩
  · linarith only [min_le_right ε (1/5)]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans b

structure Stable (d : Net p T) (q : Tariff E) (L : Finset E) (a : ℕ) (ε : ℝ) : Prop where
  pairs : ∀ x ∈ L, ∀ y ∈ L, (a:ℝ) * |q.gap x y - p.gap x y| ≤ ε
  fees : ∀ W ∈ d.tests, ∀ f : E → E, (∀ x ∈ W.rangeSet, f x ∈ L) →
    (a:ℝ) * (q.pull f).cost W ≤ (a:ℝ) * (p.pull f).cost W + ε

set_option maxHeartbeats 4000000 in
lemma stable (d : Net p T) (hL : L.Nonempty) (h : 0 < ε) (ha : 0 < a) :
    ∀ᶠ q in around p, d.Stable q L a ε := by
  have c : (0:ℝ) < a := by positivity
  have u := div_pos h c
  have k : ∀ᶠ q in around p, ∀ W ∈ d.tests, ∀ f : E → E, (∀ x ∈ W.rangeSet, f x ∈ L) →
      (q.pull f).cost W ≤ (p.pull f).cost W + ε/a :=
    (eventually_all_finset _).mpr fun W _ => around_cost p L hL W u
  filter_upwards [around_gap p L u,k] with q e g
  refine ⟨fun x hx y hy => (le_div_iff₀' c).mp (e x hx y hy),?_⟩
  intro W hW f hf
  have b := mul_le_mul_of_nonneg_left (g _ hW f hf) c.le
  rwa [mul_add,mul_div_cancel₀ _ c.ne'] at b

variable [NormedSpace ℝ E]
structure Placed (d : Net p T) (w : Tariff S) (i : E → S) (g : Grid → S) (b : Grid → E)
    (L : Finset E) (m a : ℕ) (ε R : ℝ) : Prop where
  stable : d.Stable (w.pull i) L a ε
  anchors : ∀ x, size x ≤ R → b x ∈ L
  error : ∀ x, size x ≤ R → (a:ℝ)*dist (b x) (d.loc (a*m) x) ≤ ε
  moves : ∀ x, size x ≤ R → (a:ℝ)*w.gap (g x) (i (b x)) ≤ ε

end
end Ledger.Smooth.Net
end

section
namespace Ledger.Smooth.Net.Placed
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}
variable (hp : Least p) (ha : 0 < a) (hm : 0 < m)
    (he : d.Safe ε) (u : d.Placed w i g b L m a ε R)
include hp ha hm he u

set_option maxHeartbeats 4000000 in
lemma metric (x y : Grid) (hx : size x ≤ R) (hy : size y ≤ R) :
    |(m:ℝ) * (boost a (w.pull g)).gap x y - dist (d.F x) (d.F y)| ≤ m := by
  have t (q : Tariff S) (s t v z : S) (e : (a:ℝ)*q.gap s v ≤ ε) (f : (a:ℝ)*q.gap t z ≤ ε) :
      (a:ℝ)*|q.gap s t - q.gap v z| ≤ 2*ε := by
    linarith only [e,f,mul_le_mul_of_nonneg_left (gap_change q s t v z) (Nat.cast_nonneg a)]
  have g₁ := t w _ _ _ _ (u.moves x hx) (u.moves y hy)
  have g₂ := u.stable.pairs _ (u.anchors x hx) _ (u.anchors y hy)
  rw [w.pull_gap,hp.metric] at g₂
  have g₃ := mul_le_mul_of_nonneg_left
    (gap_change p (b x) (b y) (d.loc (a*m) x) (d.loc (a*m) y)) (Nat.cast_nonneg a)
  simp only [hp.metric _ _] at g₃
  have g₄ : (a:ℝ) * |dist (b x) (b y) - dist (d.loc (a*m) x) (d.loc (a*m) y)| ≤ 2*ε := by
    linarith only [g₃,u.error x hx,u.error y hy]
  have z := abs_sub_le (w.gap (g x) (g y)) (w.gap (i (b x)) (i (b y))) (dist (b x) (b y))
  have c := abs_sub_le (w.gap (g x) (g y)) (dist (b x) (b y))
    (dist (d.loc (a*m) x) (d.loc (a*m) y))
  have r : (a:ℝ)*|w.gap (g x) (g y) - dist (d.loc (a*m) x) (d.loc (a*m) y)| ≤ 1 := by
    linarith only [g₁,g₂,g₄,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg a),he.dist]
  rw [boost,Tariff.scale_gap,Tariff.pull_gap,← d.loc_dist (Nat.mul_pos ha hm),Nat.cast_mul,
    mul_comm (a:ℝ) m,mul_assoc,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < m),
    abs_of_pos (by positivity : (0:ℝ) < a)]
  exact mul_le_of_le_one_right (by positivity) r

end
end Ledger.Smooth.Net.Placed
end

section
namespace Ledger.Smooth.Net.Placed
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}
variable (hp : Least p) (ha : 0 < a) (hm : 0 < m)
    (he : d.Safe ε) (u : d.Placed w i g b L m a ε R)
include hp ha hm he u

set_option maxHeartbeats 4000000 in
lemma chart : d.Chart (boost a (w.pull g)) m R := by
  refine ⟨u.metric hp ha hm he,?_⟩
  intro x hx W hW
  let y := fun t => x + m • d.v t
  have bnd (t : E) (ht : t ∈ W.rangeSet) : size (y t) ≤ R := by
    apply (size_add ..).trans
    rw [size_smul,mul_comm]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (d.rad W hW t ht) (by positivity))).trans hx
  have c : (0:ℝ) < a := by positivity
  have s := w.weighted_motion W (i ∘ b ∘ y) (g ∘ y) c (δ:=ε) (fun t ht => by
    rw [w.gap_swap]
    exact u.moves _ (bnd t ht))
  have l := u.stable.fees W hW (b ∘ y) fun t ht => u.anchors _ (bnd t ht)
  rw [Tariff.pull_twice] at l
  have r := p.weighted_motion W (d.loc (a*m) ∘ y) (b ∘ y) c (δ:=ε) (fun t ht => by
    rw [hp.metric,dist_comm]
    exact u.error _ (bnd t ht))
  have z : (a:ℝ) * (p.pull (d.loc (a*m) ∘ y)).cost W = (p.pull (d.F ∘ d.v)).cost W :=
    cost_ref hp d ha hm x W
  change (a:ℝ)*((w.pull g).pull y).cost W ≤ _
  rw [Tariff.pull_twice]
  linarith only [s,l,r,z,he.cost,mul_le_mul_of_nonneg_right (d.mod W hW) he.pos.le]

end
end Ledger.Smooth.Net.Placed
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}
variable {B : ℝ}

structure Panels (p : Tariff E) (R B ε : ℝ) where
  a : ℕ
  pos : 0 < a
  coarse : Samples E R ε
  fine : Samples E R (ε/a)
  labels : E → Finset E
  center : ∀ x, x ∈ labels x
  charge : ∀ x, p.width (labels x) ≤ ε/4
  join : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → (a:ℝ)*dist y x ≤ B →
    fine.take y ∈ labels (coarse.take x)

set_option maxHeartbeats 4000000 in
lemma Stage.panels (d : Stage) {p : Tariff d.E} (hp : Least p) (R B : ℝ) (he : 0 < ε) :
    Nonempty (Panels p R B ε) := by
  obtain ⟨δ,u,_,l⟩ := Smooth.small (3*d.panelFactor) _ (by positivity : 0 < ε/4)
  let γ := min δ ε
  have v : 0 < γ := lt_min u he
  obtain ⟨a,h⟩ := exists_nat_gt (max 0 (B/γ))
  have c : (0:ℝ) < a := (le_max_left _ _).trans_lt h
  obtain ⟨z⟩ := d.samples R v
  obtain ⟨w⟩ := d.samples R (lt_min v (div_pos he c))
  let D := fun x => insert x (w.points.filter fun y => dist y x ≤ 3*γ)
  have small : ∀ x, p.width (D x) ≤ ε/4 := by
    intro x
    have k : x ∈ D x := Finset.mem_insert_self ..
    have g (y : d.E) (hy : y ∈ D x) : dist y x ≤ 3*γ := by
      rcases Finset.mem_insert.mp hy with rfl|t
      · rw [dist_self];positivity
      exact (Finset.mem_filter.mp t).2
    apply (d.small_panel hp ⟨_,k⟩ g).trans
    have := d.factor_pos
    linarith only [l,mul_le_mul_of_nonneg_left (show γ ≤ δ from min_le_left _ _) this.le]
  refine ⟨⟨a,by exact_mod_cast c,
    ⟨z.points,z.take,z.mem,fun x hx => (z.close _ hx).trans (min_le_right ..)⟩,
    ⟨w.points,w.take,w.mem,fun x hx => (w.close _ hx).trans (min_le_right ..)⟩,
    D,fun x => Finset.mem_insert_self ..,small,?_⟩⟩
  intro x y hx hy e
  have r := (div_lt_iff₀ v).mp ((le_max_right ..).trans_lt h)
  have g := (mul_le_mul_iff_right₀ c).mp (e.trans r.le)
  have b := z.close _ hx
  rw [dist_comm] at b
  apply Finset.mem_insert_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨w.mem y,?_⟩
  change dist (w.take y) (z.take x) ≤ 3*γ
  linarith only [b,g,(w.close _ hy).trans (min_le_left _ _),
    dist_triangle (w.take y) y (z.take x),dist_triangle y x (z.take x)]

end
end Ledger
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

def loss (d : Net p T) (r : ℕ) := 2*d.cloud r + 1

set_option maxHeartbeats 4000000 in
lemma loss_nn (d : Net p T) (r : ℕ) : 0 ≤ d.loss r := by
  have := d.cloud_pos r
  unfold loss
  positivity

include e hm h hr in
set_option maxHeartbeats 4000000 in
lemma Chart.tightened (hx : 2*n + d.rim m r ≤ R) :
    tight (boost m (placing w)) d.F (2*n+d.M) (m*d.loss r) := by
  have b : d.M ≤ d.M * m := le_mul_of_one_le_right d.positive.le (by exact_mod_cast hm)
  have c (x : Grid) (ux : size x ≤ 2*n + d.M) :
      size x + 4*(r*m:ℝ) ≤ R := by unfold rim at hx; linarith only [ux,hx,b]
  have a (x : Grid) (ux : size x ≤ 2*n + d.M) :
      size x ≤ R := (le_add_of_nonneg_right (by positivity)).trans (c x ux)
  intro x ux y uy
  let u := blurred m r id
  let v := fixed (S:=Grid) (Toss m (r*m))
  have l : w.gap (v x) (v y) = q.gap x y := by rw [← w.pull_gap v,h.keep]
  have j := (abs_le.mp (e.metric x y (a _ ux) (a _ uy))).1
  have t : q.gap x y ≤ w.gap (u x) (u y) + 2*d.cloud r := by
    have z : w.gap (u x) (v x) ≤ d.cloud r := e.point h hm hr.1 _ (c x ux)
    rw [w.gap_swap] at z
    have s : w.gap (u y) (v y) ≤ d.cloud r := e.point h hm hr.1 _ (c y uy)
    linarith only [l,w.gap_triangle (v x) (u x) (v y),w.gap_triangle (u x) (u y) (v y),z,s]
  rw [boost,placing,Tariff.scale_gap,Tariff.pull_gap,loss]
  change _ ≤ (m:ℝ) * w.gap (u x) (u y) + _
  linarith only [j,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg m)]

omit [NormedAddCommGroup E] in
set_option maxHeartbeats 4000000 in
lemma work_boost (m : ℕ) (q : Tariff Grid) (T : Pack E) (v : E → Grid) (n : ℕ) :
    Work (boost m q) v n T = m * Work q v n T := by
  unfold Work
  rw [Finset.mul_sum]
  rfl

include e hm hr in
set_option maxHeartbeats 4000000 in
theorem Chart.lower (hx : 2*n + d.rim m r ≤ R) :
    (n:ℝ)^2 * (p.cost T - 1) ≤
    m * Work q d.v (n+r*m+r*m) T + d.C * (n * (2*(m*d.loss r))) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero r := ⟨hr.1.ne'⟩
  obtain ⟨w,k⟩ := q.means (Toss m (r*m))
  have a := d.force (boost m (placing w)) n (m*d.loss r) (mul_nonneg (by positivity) (d.loss_nn _))
    (e.tightened k hr hm hx)
    (fun x ux => e.fine_cost k hr hm x ((add_le_add ux le_rfl).trans hx))
  rw [work_boost] at a
  apply a.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Work localize placing
  simp only [Tariff.pull_twice]
  exact average k hr.1 hm n d.v T id

end
end Ledger.Smooth.Net
end

section
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

def zone (d : Net p T) (r H : ℕ) := 2*H + (d.M + 4*r)

set_option maxHeartbeats 4000000 in
lemma zone_pos (d : Net p T) (r H : ℕ) : 0 < d.zone r H := by
  have := d.positive
  unfold zone
  positivity

def Enough (d : Net p T) (r H : ℕ) : Prop := 0 < H ∧ ∀ m : ℕ, 0 < m → ∀ q : Tariff Grid,
    d.Chart q m (d.zone r H * m) →
    (H:ℝ)^2 * (p.cost T - 2) * m ≤ Work q d.v (H*m) T

include hr in
set_option maxHeartbeats 4000000 in
theorem choose_side : ∃ H, d.Enough r H := by
  obtain ⟨z,hz⟩ := exists_nat_gt (max (r:ℝ) (8*r*p.cost T + 2*d.C*d.loss r))
  have sz := (le_max_left _ _).trans hz.le
  have us : 0 < z := by
    have s : r ≤ z := by exact_mod_cast sz
    exact hr.1.trans_le s
  have h := (le_max_right _ _).trans hz.le
  have c : ((z:ℝ) + r + r)^2 * (p.cost T - 2) + 2*d.C*z*d.loss r ≤
      (z:ℝ)^2 * (p.cost T - 1) := by
    have a := mul_nonneg (p.cost_pos T) (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr sz))
    nlinarith only [a,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg z),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) z) (Nat.cast_nonneg r),sq_nonneg (r:ℝ)]
  refine ⟨z+r+r,by omega,?_⟩
  intro m hm q e
  have l : 2*((z*m:ℕ):ℝ) + d.rim m r ≤ d.zone r (z+r+r)*m := by
    unfold zone rim
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg m)]
  have y := e.lower hr hm l
  rw [Nat.add_mul,Nat.add_mul]
  push_cast at y ⊢
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
  linarith only [y,mul_le_mul_of_nonneg_right c (sq_nonneg (m:ℝ))]

end
end Ledger.Smooth.Net
end

section
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}
variable [Fintype J] {w : Tariff (J → S)} (h : Bary p J w)
include h

set_option maxHeartbeats 4000000 in
lemma change_sites (f : I → S) :
    Bary (p.pull f) J (w.pull (fun u : J → I => f ∘ u)) where
  keep := by
    rw [Tariff.pull_twice,show ((fun u : J → I => f ∘ u) ∘ fixed J) =
      fixed J ∘ f from rfl,← Tariff.pull_twice,h.keep]
  symmetric x e := by
    rw [Tariff.pull_gap]
    exact h.symmetric (f ∘ x) e
  jensen g A := by
    simp only [Tariff.pull_twice]
    exact h.jensen (fun i => f ∘ (g i)) A

set_option maxHeartbeats 4000000 in
lemma scale (c : ℝ) (hc : 0 ≤ c) :
    Bary (p.scale c hc) J (w.scale c hc) where
  keep := by
    apply Tariff.ext
    intro A
    change c * w.pull (fixed J) A = c * p A
    rw [h.keep]
  symmetric x e := by rw [Tariff.scale_gap,h.symmetric,mul_zero]
  jensen f A := by
    change _ * (c*w.pull f A) ≤ ∑ j, c*p.pull (fun i => f i j) A
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.jensen f A) hc

end
end Ledger.Bary
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}

structure Layout (p : Tariff E) (T : Pack E) where
  d : Net p T
  r : ℕ
  H : ℕ
  wide : d.Wide r
  side : d.Enough r H
  ε : ℝ
  safe : d.Safe ε
  groups : Panels p (d.M * d.zone r H) (d.M * (4*r)) ε

set_option maxHeartbeats 4000000 in
theorem layout (s : Stage) {p : Tariff s.E} (hp : Least p) (T : Pack s.E) (U : Finset (Pack s.E)) :
    ∃ l : Layout p T, U ⊆ l.d.tests := by
  obtain ⟨d,e⟩ := net hp (fine s) T U
  obtain ⟨r,hr⟩ := d.wide
  obtain ⟨H,hH⟩ := Net.choose_side hr
  obtain ⟨ε,hε⟩ := d.safe
  obtain ⟨w⟩ := s.panels hp (d.M * d.zone r H) (d.M * (4*r)) hε.pos
  exact ⟨⟨d,r,H,hr,hH,ε,hε,w⟩,e⟩

namespace Layout

variable (l : Layout p T)

abbrev a := l.groups.a
abbrev centers := l.groups.coarse.points
abbrev labels := l.groups.labels
def anchor (j : ℕ) (x : Grid) := l.groups.coarse.take (l.d.loc j x)
def sample (j : ℕ) (x : Grid) := l.groups.fine.take (l.d.loc j x)
def radius (j : ℕ) := l.d.zone l.r l.H * j

def Ready (q : Tariff E) : Prop :=
  l.d.Stable q l.centers 1 l.ε ∧
  l.d.Stable q l.groups.fine.points l.a l.ε ∧
  ∀ c ∈ l.centers, q.width (l.labels c) ≤ l.ε/2

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma nearby : ∀ᶠ q in around p, l.Ready q := by
  have k : ∀ᶠ q in around p, ∀ c ∈ l.centers, q.width (l.labels c) ≤ l.ε/2 := by
    apply (eventually_all_finset _).mpr
    intro c _
    filter_upwards [around_width p (l.labels c) (by have := l.safe.pos; positivity :
      0 < l.ε/4)] with q h
    exact h.trans (by linarith only [l.groups.charge c])
  exact (l.d.stable l.groups.coarse.live l.safe.pos one_pos).and
    ((l.d.stable l.groups.fine.live l.safe.pos l.groups.pos).and k)

set_option maxHeartbeats 4000000 in
lemma in_range (hj : 0 < j) (hx : size x ≤ l.radius j) :
    ‖l.d.loc j x‖ ≤ l.d.M * l.d.zone l.r l.H := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (j:ℝ))).mp
  apply (l.d.loc_norm hj _).trans
  unfold radius at hx
  linarith only [mul_le_mul_of_nonneg_left hx l.d.positive.le]
end Layout

end
end Ledger.Smooth
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
open scoped Pointwise
variable {S I J : Type} {p q : Tariff S} {D : Finset S} {b : ℝ}

def flag (D : Finset S) := Tile.diag (Subtype.val : ↥D → S) (Fin 2)

set_option maxHeartbeats 4000000 in
lemma Tariff.flag_fee (p : Tariff S) (D : Finset S) :
    p.tile (flag D) = p.width D * log 2 := by
  rw [Tariff.width,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rfl

set_option maxHeartbeats 4000000 in
lemma Tariff.tile_prod (p : Tariff S) (K : Finset I) (f : I → Tile S) :
    p.tile (∏ i ∈ K, f i) = ∑ i ∈ K, p.tile (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.tile_mul,k]

set_option maxHeartbeats 4000000 in
lemma Tariff.menu_prod (p : Tariff S) (K : Finset I) (f : I → Menu S) :
    p (∏ i ∈ K, f i) = ∑ i ∈ K, p (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.times,k]

set_option maxHeartbeats 4000000 in
lemma Tariff.in_flag {x y : S} (p : Tariff S) (hx : x ∈ D) (hy : y ∈ D) :
    p.gap x y ≤ p.width D :=
  p.width_mono (Finset.insert_nonempty ..) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))

end
end Ledger
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}

set_option maxHeartbeats 4000000 in
lemma anchor_in (j : ℕ) (x : Grid) : l.anchor j x ∈ l.centers :=
  l.groups.coarse.mem _

set_option maxHeartbeats 4000000 in
theorem forced (hp : Least p) (hj : 0 < j) (h : l.Ready (w.pull i))
    (u : ∀ x, size x ≤ l.radius j → w.gap (g x) (i (l.anchor j x)) ≤ l.ε) :
    (l.H:ℝ)^2 * (p.cost T - 2) * j ≤ Work (w.pull g) l.d.v (l.H*j) T := by
  have t : l.d.Placed w i g (l.anchor j) l.centers j 1 l.ε (l.radius j) := by
    refine ⟨h.1,fun x _ => l.anchor_in j x,?_,?_⟩
    · intro x hx
      rw [Nat.cast_one,one_mul,one_mul]
      exact l.groups.coarse.close _ (l.in_range hj hx)
    intro x hx
    rw [Nat.cast_one,one_mul]
    exact u x hx
  have z := t.chart hp one_pos hj l.safe
  have b : Net.boost 1 (w.pull g) = w.pull g := Tariff.ext fun A => by
    simp [Net.boost]
  rw [b] at z
  exact l.side.2 _ hj _ z

set_option maxHeartbeats 4000000 in
theorem sample_chart (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i)) :
    l.d.Chart (Net.boost l.a (w.pull (i ∘ l.sample (l.a*m)))) m (l.radius (l.a*m)) := by
  have t : l.d.Placed w i (i ∘ l.sample (l.a*m)) (l.sample (l.a*m))
      l.groups.fine.points m l.a l.ε (l.radius (l.a*m)) := by
    refine ⟨h.2.1,fun _ _ => l.groups.fine.mem _,?_,?_⟩
    · intro x hx
      have v := Nat.mul_pos l.groups.pos hm
      exact (le_div_iff₀' (by exact_mod_cast l.groups.pos : 0 < (l.a:ℝ))).mp
        (l.groups.fine.close _ (l.in_range v hx))
    intro x _
    rw [Function.comp_apply,w.gap_self,mul_zero]
    exact l.safe.pos.le
  exact t.chart hp l.groups.pos hm l.safe

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}

abbrev Slots (m : ℕ) := Toss m (l.r*m)

def pick (m : ℕ) (x : Grid) (t : l.Slots m) :=
  if size x + 4*(l.r*m:ℝ) ≤ l.radius (l.a*m) then l.sample (l.a*m) (x + noise t)
  else l.anchor (l.a*m) x

set_option maxHeartbeats 4000000 in
lemma pick_in (hm : 0 < m) (x : Grid) (t : l.Slots m) :
    l.pick m x t ∈ l.labels (l.anchor (l.a*m) x) := by
  unfold pick
  split
  · rename_i hx
    have f := size_noise t
    push_cast at f
    have b : size (x+noise t) ≤ l.radius (l.a*m) :=
      (size_add ..).trans ((add_le_add le_rfl f).trans hx)
    have c := Nat.mul_pos l.groups.pos hm
    refine l.groups.join _ _ (l.in_range c ((le_add_of_nonneg_right (by positivity)).trans hx))
      (l.in_range c b) ?_
    rw [Net.loc_add,dist_eq_norm,add_sub_cancel_left]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
    have h := (l.d.loc_norm c (noise t)).trans (mul_le_mul_of_nonneg_left f l.d.positive.le)
    rw [Nat.cast_mul] at h
    linarith only [h]
  exact l.groups.center _

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma slack (m : ℕ) (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ)) :
    size x + l.d.rim m l.r ≤ l.radius (l.a*m) := by
  have ge : (m:ℝ) ≤ l.a*m := by
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast l.groups.pos
  have h := mul_le_mul_of_nonneg_left ge
    (by have := l.d.positive; positivity : 0 ≤ l.d.M + 4*l.r)
  unfold radius Net.zone Net.rim
  push_cast at hx ⊢
  linarith only [hx,h]

set_option maxHeartbeats 4000000 in
lemma pick_used (hm : 0 < m) (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ))
    (y : Grid) (hy : size y ≤ l.d.M) :
    l.pick m (x+y) = blurred m l.r (l.sample (l.a*m)) (x+y) := by
  have ge : l.d.M ≤ l.d.M * m := le_mul_of_one_le_right l.d.positive.le
    (by exact_mod_cast hm)
  have e := l.slack m hx
  unfold Net.rim at e
  have d : size (x+y) + 4*(l.r*m:ℝ) ≤ l.radius (l.a*m) := by
    linarith only [e,ge,hy,size_add x y]
  funext t
  simp only [pick,ite_eq_left d,blurred]

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}

def assignment (i : E → S) (m : ℕ) (x : Grid) : l.Slots m → S := i ∘ l.pick m x

set_option maxHeartbeats 4000000 in
theorem upper (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i))
    {u : Tariff (l.Slots m → S)} (b : Bary w (l.Slots m) u)
    (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ))
    (W : Pack E) (hW : W ∈ l.d.tests) :
    ((l.a*m:ℕ):ℝ) * (u.pull (fun s => l.assignment i m (x + l.d.v s))).cost W ≤ p.cost W + 1 := by
  let f := i ∘ l.sample (l.a*m)
  let v := fun y : l.Slots m → Grid => f ∘ y
  have j : Bary (Net.boost l.a (w.pull f)) (l.Slots m)
      ((u.pull v).scale l.a (by positivity)) := (b.change_sites f).scale _ _
  have t := ((l.sample_chart hp hm h).fine_cost j l.wide hm _ (l.slack m hx) W hW).trans
    (l.d.close W hW)
  change (m:ℝ) * ((l.a:ℝ)*(((u.pull v).pull (blurred m l.r id)).pull
    (fun s => x + l.d.v s)).cost W) ≤ _ at t
  rw [Tariff.pull_twice,Tariff.pull_twice,← mul_assoc,mul_comm (m:ℝ)] at t
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => (l.a:ℝ)*m*z) ?_)) t
  apply Tariff.pull_same
  intro s hs
  unfold assignment
  rw [l.pick_used hm hx _ (l.d.rad W hW s ((W.mem_rangeSet _).mpr hs))]
  rfl

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}

def domain (j : ℕ) := Classical.choose (covers (l.radius j))
def panel (j : ℕ) (c : E) : Finset (E ⊕ Grid) :=
  (l.labels c).image Sum.inl ∪ ((l.domain j).filter (fun x => l.anchor j x = c)).image Sum.inr

def reserve : Tile E := ∏ c ∈ l.centers, flag (l.labels c)
def loose : Tile E := ∏ c ∈ l.centers, flag (insert 0 (l.labels c))
def tether (j : ℕ) := ∏ c ∈ l.centers, flag (l.panel j c)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma mem_domain (j : ℕ) (x : Grid) : x ∈ l.domain j ↔ size x ≤ l.radius j :=
  Classical.choose_spec (covers _) _

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma live (c : E) : (l.labels c).Nonempty := ⟨c,l.groups.center _⟩

set_option maxHeartbeats 4000000 in
lemma old_in {z : E} (hz : z ∈ l.labels c) (j : ℕ) : Sum.inl z ∈ l.panel j c :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)

set_option maxHeartbeats 4000000 in
lemma site_in (hx : size x ≤ l.radius j) : Sum.inr x ∈ l.panel j (l.anchor j x) :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨(l.mem_domain _ _).mpr hx,rfl⟩))

set_option maxHeartbeats 4000000 in
lemma occupied (j : ℕ) (c : E) : (l.panel j c).Nonempty :=
  ⟨_,l.old_in (l.groups.center c) j⟩

set_option maxHeartbeats 4000000 in
lemma base_le (u : Tariff (E ⊕ Grid)) (j : ℕ) (c : E) :
    (u.pull Sum.inl).width (l.labels c) ≤ u.width (l.panel j c) := by
  rw [u.pull_width _ _ (l.live c)]
  let _ : DecidableEq (E ⊕ Grid) := fun _ _ => Classical.propDecidable _
  apply u.width_mono
  · exact Finset.image_nonempty.mpr (l.live c)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  exact l.old_in hy _

set_option maxHeartbeats 4000000 in
lemma lower (u : Tariff (E ⊕ Grid)) (j : ℕ) : (u.pull Sum.inl).tile l.reserve ≤ u.tile (l.tether j) := by
  rw [reserve,tether,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee]
  exact mul_le_mul_of_nonneg_right (l.base_le u j c) (Real.log_nonneg (by norm_num))

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}

def margin := l.ε/2 * log 2

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma margin_pos : 0 < l.margin :=
  mul_pos (half_pos l.safe.pos) (Real.log_pos (by norm_num))

set_option maxHeartbeats 4000000 in
lemma difference (u : Tariff (E ⊕ Grid)) (j : ℕ) (hc : c ∈ l.centers) :
    (u.width (l.panel j c) - (u.pull Sum.inl).width (l.labels c)) * log 2 ≤
      u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve := by
  rw [tether,reserve,Tariff.tile_prod,Tariff.tile_prod,← Finset.sum_sub_distrib]
  simp only [Tariff.flag_fee,← sub_mul]
  exact Finset.single_le_sum (f:=fun z => (u.width (l.panel j z) -
    (u.pull Sum.inl).width (l.labels z)) * log 2)
    (fun z _ => mul_nonneg (sub_nonneg.mpr (l.base_le ..)) (Real.log_nonneg (by norm_num))) hc

set_option maxHeartbeats 4000000 in
lemma close_hidden (h : l.Ready (u.pull Sum.inl))
    (e : u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve ≤ l.margin)
    (x : Grid) (hx : size x ≤ l.radius j) :
    u.gap (Sum.inr x) (Sum.inl (l.anchor j x)) ≤ l.ε := by
  apply (u.in_flag (l.site_in hx) (l.old_in (l.groups.center _) j)).trans
  have k := l.anchor_in j x
  have b := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    ((l.difference u j k).trans e)
  linarith only [b,h.2.2 _ k]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma funding : ∃ A : ℕ, (l.H:ℝ)^2 * (p.cost T - 2) ≤ A*l.margin := by
  obtain ⟨A,h⟩ := exists_nat_gt ((l.H:ℝ)^2 * (p.cost T - 2) / l.margin)
  exact ⟨A,((div_lt_iff₀ l.margin_pos).mp h).le⟩

set_option maxHeartbeats 4000000 in
lemma total (hp : Least p) (hj : 0 < j) (h : l.Ready (u.pull Sum.inl))
    {A : ℕ} (ha : (l.H:ℝ)^2 * (p.cost T - 2) ≤ A*l.margin) :
    (l.H:ℝ)^2 * (p.cost T - 2) * j ≤ Work (u.pull Sum.inr) l.d.v (l.H*j) T +
     (A*j:ℝ)*(u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve) := by
  rcases le_total (u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve) l.margin with e|e
  · exact (l.forced hp hj h (l.close_hidden h e)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (l.lower u j))))
  have m : 0 ≤ Work (u.pull Sum.inr) l.d.v (l.H*j) T :=
    Finset.sum_nonneg fun _ _ => Tariff.cost_pos _ _
  have z := ha.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg A))
  linarith only [m,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg j)]

end
end Ledger.Smooth.Layout
end
