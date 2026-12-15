import Conjectures.Goldbach.PcSphericalMobiusParity.Joint

open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

omit [Fintype ι] in
theorem turn_off {S : Finset ι} {i : ι} (hi : i ∉ S) (r z a) :
    m.turn S (update r i a) z = m.turn S r z := by
  funext j
  by_cases h : j = i
  · subst j; simp [turn,hi]
  · simp [turn,update_of_ne h]

omit [Fintype ι] in
theorem turn_on (S : Finset ι) (i : ι) (r z a) :
    m.turn (insert i S) (update r i a) z =
      update (m.turn S r z) i ((m.s i).flip a (z i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [turn]
  · simp [turn,h]

theorem mix {i : ι} (hi : i ∈ m.J) {z : Pair ι} (hz : z ∈ grid m.states)
    (f : Pt → ℝ) :
    (∑ a ∈ m.plans i, m.eW z i a * f ((m.s i).flip a (z i))) =
      m.mu i (z i) * (m.s i).trans f (z i) := by
  rw [m.mu_active hi,← (m.s i).mixed f (mem.mp hz i)]
  simp only [eW,edge,prob,hi,ite_true,plans,Params.w,ite_mul,zero_mul]

theorem one_step {S : Finset ι} {i : ι} (hi : i ∈ m.J) (hs : i ∉ S) (f)
    {H : Plan ι → Pair ι → ℝ} (hH : ∀ r z a, H (update r i a) z = H r z) :
    m.joint (fun r z => H r z * f (m.turn (insert i S) r z)) =
      m.joint (fun r z => H r z * m.K i f (m.turn S r z)) := by
  rw [m.joint_alt,m.joint_alt]
  refine sum_congr rfl ?_
  intro z hz
  have hn : (∑ a ∈ m.plans i, m.eW z i a) ≠ 0 := by
    change m.mu i (z i) ≠ 0
    rw [m.mu_active hi]
    exact ((m.s i).mass_pos (mem.mp hz i)).ne'
  apply mul_left_cancel₀ hn
  rw [← raw_resample,← raw_resample]
  unfold av
  refine sum_congr rfl fun r _ => ?_
  congr 1
  simp only [hH,m.turn_on,m.turn_off hs,← sum_mul]
  rw [show (∑ a ∈ m.plans i, m.eW z i a) = m.mu i (z i) from rfl]
  simp only [mul_left_comm (m.eW z i _) (H r z),← mul_sum]
  rw [m.mix hi hz (fun u => f (update (m.turn S r z) i u))]
  have he : m.turn S r z i = z i := ite_eq_right hs
  rw [K,he]
  ring

theorem reveal {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) (hn : l.Nodup) (f)
    {H : Plan ι → Pair ι → ℝ} (hH : ∀ i ∈ l, ∀ r z a, H (update r i a) z = H r z) :
    m.joint (fun r z => H r z * f (m.turn l.toFinset r z)) =
      m.joint (fun r z => H r z * m.walk l.reverse f z) := by
  induction l generalizing f with
  | nil =>
    have he (r z) : m.turn ∅ r z = z := by ext <;> simp [turn]
    simp only [List.toFinset_nil,he,List.reverse_nil,walk]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hi',hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp hH
    have he (k : List ι) : m.walk (k ++ [i]) f = m.walk k (m.K i f) := by
      induction k with
      | nil => rfl
      | cons j k h => rw [List.cons_append,walk,walk,h]
    rw [List.toFinset_cons,List.reverse_cons,he,m.one_step hi
      (show i ∉ l.toFinset by simpa using hi') f h1,ih hl hn (m.K i f) h2]

theorem correlate {S : Finset ι} (hs : S ⊆ m.J) (g f : Pair ι → ℝ) :
    m.joint (fun r z => g z * f (m.flip r z)) =
      m.joint (fun r z => g (m.turn Sᶜ r z) * m.walk S.toList.reverse f z) := by
  have hr := m.reveal (l := S.toList)
    (fun i hi => hs (mem_toList.mp hi)) (nodup_toList _) f
    (H := fun r z => g (m.turn Sᶜ r z)) (fun i hi r z a =>
      congrArg g (m.turn_off (show i ∉ Sᶜ by simpa using hi) r z a))
  rw [toList_toFinset] at hr
  rw [← hr,m.joint_turn Sᶜ]
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) (sum_congr rfl fun z hz => ?_)
  dsimp only
  rw [m.flip_turn _ _ hz,compl_compl]

theorem K_bound {i : ι} (hi : i ∈ m.J) {f : Pair ι → ℝ}
    (hf : ∀ z ∈ grid m.states, |f z| ≤ 1) (z) (hz : z ∈ grid m.states) :
    |m.K i f z| ≤ 1 := by
  have hp : 0 < m.mu i (z i) := by
    rw [m.mu_active hi]
    exact (m.s i).mass_pos (mem.mp hz i)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,← abs_of_pos hp,← abs_mul,K,← m.mix hi hz]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [abs_of_pos hp]
  refine sum_le_sum ?_
  intro a _
  rw [abs_mul,eW,abs_of_nonneg (m.edge_nn ..)]
  by_cases h : (m.s i).ok a (z i)
  · exact mul_le_of_le_one_right (m.edge_nn ..) (hf _
      (upd hz ((m.s i).sqr_subset a ((m.s i).flip_mem (((m.s i).mem_sqr _ a).mpr h)))))
  · simp [edge,h]

theorem walk_bound {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) {f : Pair ι → ℝ}
    (hf : ∀ z ∈ grid m.states, |f z| ≤ 1) :
    ∀ z ∈ grid m.states, |m.walk l f z| ≤ 1 := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    exact m.K_bound hi (ih hl)

end SpherePC.Model
