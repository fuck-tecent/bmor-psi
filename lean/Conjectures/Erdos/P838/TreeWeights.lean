import Conjectures.Erdos.P838.TreeLocal

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree.Plan
open Poset

variable {R : Rules} {X : State} {F D : Finset Pt} {ρ K : ℝ} (P : Plan X)

lemma via_paths (g : Cell → ℝ) :
    (∑ c ∈ P.cells, P.π c * g c) =
    ∑ C ∈ P.paths, P.q C * ∑ c ∈ C, P.a c * g c := by
  rw [paths,← Poset.sum_mul_marginal]
  apply sum_congr rfl
  intro c hc
  rw [π,P.opt.marginal_eq c hc,mul_right_comm]
  rfl

def variation (r : Cell → ℝ) (C : Finset Cell) :=
  ∑ c ∈ C, ∑ d ∈ C, P.a c * P.a d * |r c - r d|

def error (r : Cell → ℝ) := ∑ C ∈ P.paths, P.q C * P.variation r C

lemma avg_chain {r t : Cell → ℝ} {C : Finset Cell} {G : ℝ}
    (hC : C ∈ P.paths) (hq : 0 < P.q C)
    (hr : ∀ c ∈ P.cells, 0 ≤ r c) (ht : ∀ c ∈ P.cells, 0 ≤ t c ∧ t c ≤ 1)
    (hg : ∑ c ∈ C, P.a c * t c ≤ G) :
    (∑ c ∈ C, P.a c * (r c * t c)) ≤
      (∑ c ∈ C, P.a c * r c) * G + P.variation r C := by
  have hm : C ⊆ P.cells := (mem_chains.mp hC).1
  have hw := P.opt.tight C hC hq
  have hh (c : Cell) (hc : c ∈ C) (d : Cell) (hd : d ∈ C) :
      P.a c * (r c * t c) * P.a d ≤
      P.a c * t c * (P.a d * r d) + P.a c * P.a d * |r c - r d| := by
    have h1 : (r c-r d) * t c ≤ |r c-r d| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (ht c (hm hc)).1).trans
        (mul_le_of_le_one_right (abs_nonneg _) (ht c (hm hc)).2)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (P.positive (hm hc)).le (P.positive (hm hd)).le)
    linarith
  calc
    _ = ∑ c ∈ C, ∑ d ∈ C, P.a c * (r c * t c) * P.a d := by
      simp_rw [←mul_sum,hw,mul_one]
    _ ≤ ∑ c ∈ C, ∑ d ∈ C, (P.a c * t c * (P.a d * r d) +
          P.a c * P.a d * |r c - r d|) :=
      sum_le_sum fun c hc => sum_le_sum fun d hd => hh c hc d hd
    _ = (∑ c ∈ C, P.a c * r c) * (∑ c ∈ C, P.a c * t c) + P.variation r C := by
      simp_rw [sum_add_distrib,←mul_sum,←sum_mul]
      rw [mul_comm]
      rfl
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hg
      (sum_nonneg fun c hc => mul_nonneg (P.positive (hm hc)).le (hr c (hm hc)))) _

lemma avg {r t : Cell → ℝ} {G : ℝ}
    (hr : ∀ c ∈ P.cells, 0 ≤ r c) (ht : ∀ c ∈ P.cells, 0 ≤ t c ∧ t c ≤ 1)
    (hg : ∀ C ∈ P.paths, ∑ c ∈ C, P.a c * t c ≤ G) :
    (∑ c ∈ P.cells, P.π c * (r c * t c)) ≤
      (∑ c ∈ P.cells, P.π c * r c) * G + P.error r := by
  rw [P.via_paths,P.via_paths,error,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro C hC
  rw [mul_assoc,←mul_add]
  rcases (P.opt.nonneg _ hC).eq_or_lt with h|h
  · simp [←h]
  exact mul_le_mul_of_nonneg_left (P.avg_chain hC h hr ht (hg C hC)) h.le

lemma active_fiber (Z : Sensor X) (h : Thin R X.s) (hp : 0 < ρ)
    (hk : 2 * Real.exp (-6*R.η) ≤ ρ * K) (hl : P.Lifts R)
    (hF : F ⊆ X.s) {D' : Finset Pt} (hD : D' ⊆ D) (htest : ∀ i ∈ D', i ∈ F → test R X.μ ρ i) :
    (∑ c ∈ P.cells, P.future Z R ρ D' F c) ≤
      worth R X.μ ρ D F + P.error (P.fraction F) + P.cells.card * K := by
  obtain ⟨U,_,he⟩ := worth_attained R X.μ ρ D F
  obtain ⟨t,ht,hg⟩ := P.local_scores Z h hp hk hl hF U hD htest
  have hmf : ∀ i ∈ F, P.f i ∈ P.cells := fun i hi => P.mem (hF hi)
  have hb : (∑ c ∈ P.cells, P.π c * P.fraction F c) = mass X.μ F := by
    refine (sum_congr rfl (fun _ hc => P.frac_mass F hc)).trans ?_
    exact mass_fiber_sum F X.μ P.f hmf
  have hh := P.avg (fun _ hc => P.frac_pos hF hc) (fun c hc => ⟨(ht c hc).1,(ht c hc).2.1⟩) hg
  rw [hb] at hh
  refine (sum_le_sum (fun c hc => (ht c hc).2.2)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mass_fiber_sum_diff _ _ _ _ hmf,sum_const,nsmul_eq_mul,he]
  simp only [mul_assoc]
  linarith

def spread (W : Pt → Record) :=
  ∑ w ∈ X.s.image W, P.error (P.fraction (fiber X.s W w))

def extend (ρ : Record → ℝ) : Record → ℝ
  | [] => 1
  | c::w => ρ w / P.a c

def screen (R : Rules) (μ : Pt → ℝ) (ρ : Record → ℝ) (D : Finset Pt) (W : Pt → Record) :=
  D.filter (fun i => test R μ (ρ (W i)) i)

lemma active (Z : Sensor X) (h : Thin R X.s) {ρ : Record → ℝ}
    (hl : P.Lifts R) (D : Finset Pt) (W : Pt → Record)
    (hp : ∀ w ∈ X.s.image W, 0 < ρ w)
    (hk : ∀ w ∈ X.s.image W, 2 * Real.exp (-6*R.η) ≤ ρ w * K) :
    (∑ o ∈ Z.obs, Z.pr o *
      value R (Z.step o) (P.extend ρ) (screen R X.μ ρ D W) (save W P.f)) ≤
      value R X ρ D W + P.spread W + (X.s.image W).card * (P.cells.card * K) := by
  let D' := screen R X.μ ρ D W
  have hs (o : Event) (ho : o ∈ Z.obs) :
      Z.pr o * value R (Z.step o) (P.extend ρ) D' (save W P.f) =
      ∑ w ∈ X.s.image W, ∑ c ∈ P.cells,
        Z.pr o * worth R (Z.step o).μ (ρ w / P.a c) D'
          ((Z.step o).s ∩ fiber (fiber X.s W w) P.f c) := by
    rw [value_save _ _ _ _ _ _ (Z.smaller o ho)]
    simp only [mul_sum]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro c _
    have he : piece (Z.step o).s W w P.f c =
        (Z.step o).s ∩ fiber (fiber X.s W w) P.f c := by
      ext i
      simp only [mem_piece,mem_inter,mem_fiber]
      exact ⟨fun hh => ⟨hh.1.1,⟨Z.smaller o ho hh.1.1,hh.1.2⟩,hh.2⟩,
        fun hh => ⟨⟨hh.1,hh.2.1.2⟩,hh.2.2⟩⟩
    rw [he]
    rfl
  rw [sum_congr rfl hs,sum_comm,value,spread,←sum_add_distrib,←nsmul_eq_mul,←sum_const,
    ←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rw [sum_comm]
  apply P.active_fiber Z h (hp w hw) (hk w hw) hl (fiber_sub X.s W w) (D' := D')
    (filter_subset _ _)
  intro i hi hif
  rw [← (mem_fiber.mp hif).2]
  exact (mem_filter.mp hi).2

end Erdos838.Tree.Plan
