import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyGrid

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

def margin (m : ℕ) := log 2 + 3 * log ((m + 1 : ℕ) : ℝ)

lemma lower_gain {N x t z m : ℕ} {δ u : ℝ} (hz : 0 < z) (hzx : z < x) (hn : 2*x ≤ N)
    (ht : 0 < t) (htm : t ≤ m)
    (hw : weight N x ≤ log (N : ℝ) + u)
    (hb : bin (exp (u + δ * log (N : ℝ))) z = bin (exp (u + δ * log (N : ℝ))) x) :
    δ * log (N : ℝ) - margin m ≤ gain N x t z := by
  have hn' : 0 < N := by omega
  have hc : x < N := by omega
  have h1 := no_close hz hzx _ hb
  have h2 := log_half hn' (Nat.sub_pos_of_lt hc) (by omega)
  have ht' : log (t : ℝ) ≤ log ((m+1 : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast htm.trans (Nat.le_succ _))
  have hd : log (distVal x t z : ℝ) ≤ log ((x-z : ℕ) : ℝ) + log ((m+1 : ℕ) : ℝ) := by
    have hp := Nat.sub_pos_of_lt hzx
    have h : distVal x t z ≤ (x-z)*(m+1) := by
      unfold distVal
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact Nat.add_le_add_right (htm.trans (Nat.le_mul_of_pos_left m hp)) _
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by unfold distVal; positivity) (by exact_mod_cast h)
  unfold margin gain chargeAt loss
  linarith only [h1, h2, ht', hd, hw]

structure Low (N : ℕ) (u : ℝ) (x : ℕ) : Prop where
  pos : 0 < x
  lt : x < N
  prim : x.Coprime N
  bound : weight N x ≤ log (N : ℝ) + u

lemma interval_size {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (u : ℝ) (s : Finset ℕ) (b : ℕ),
      (∀ x ∈ s, Low N u x ∧ 2*x ≤ N ∧ bin (exp (u + δ * log (N : ℝ))) x = b) →
      s.card ≤ c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / δ)
  have hc : 0 < k * δ - 3 := sub_pos.mpr ((div_lt_iff₀ hδ).mp hk)
  obtain ⟨P, C, hp, ⟨d, hd⟩, ub⟩ := uniform k
  obtain ⟨m, _, hg⟩ := grid P hp hd
  refine ⟨m + m, ?_⟩
  filter_upwards [hg, eventually_ge_atTop (2*m),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop ((C + k * margin m) / (k * δ - 3)))] with N hN hNm hlog
  intro u s b hs
  by_contra! hm
  obtain ⟨z, x, t, hz, hx, hzx, ht, he⟩ := hN s hm.le
  have hz' := hs z hz
  have hh (i) := hs _ (hx i)
  have hf : Family N z x t :=
    ⟨hz'.1.pos, hz'.1.lt, hzx, fun i => (hh i).2.1, fun i => (hh i).1.prim,
      fun i => (ht i).1, fun i => (Nat.mul_le_mul_left 2 (ht i).2).trans hNm⟩
  have ll (i) := lower_gain hz'.1.pos (hzx i) (hh i).2.1 (ht i).1 (ht i).2
    (hh i).1.bound (hz'.2.2.trans (hh i).2.2.symm)
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ll i)).trans (ub hf he)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hgt : (C + k * margin m) / (k * δ - 3) < log (N : ℝ) := hlog
  linarith only [h, (div_lt_iff₀ hc).mp hgt]

lemma Low.reflect {N x : ℕ} {u : ℝ} (hx : Low N u x) : Low N u (N-x) := by
  refine ⟨Nat.sub_pos_of_lt hx.lt, Nat.sub_lt (hx.pos.trans hx.lt) hx.pos,
    (Nat.coprime_self_sub_left hx.lt.le).mpr hx.prim, ?_⟩
  unfold weight
  rw [Nat.sub_sub_self hx.lt.le, add_comm]
  exact hx.bound

lemma uniform_card {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (u : ℝ) (s : Finset ℕ),
      (∀ x ∈ s, Low N u x) →
      s.card ≤ c * (bin (exp (u + δ * log (N : ℝ))) N + 1) := by
  classical
  obtain ⟨k, hk⟩ := interval_size hδ
  refine ⟨2*k, ?_⟩
  filter_upwards [hk] with N hN
  intro u s hs
  let r := (Finset.range N).filter (fun x => Low N u x ∧ 2*x ≤ N)
  let f (x : ℕ) := min x (N-x)
  have hf (x : ℕ) (hx : x ∈ s) : f x ∈ r := by
    have h := hs x hx
    simp only [r, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_le_of_lt (min_le_left ..) h.lt, ?_, by unfold f; omega⟩
    rcases min_choice x (N-x) with e|e
    · exact (show f x = x from e).symm ▸ h
    · exact (show f x = N-x from e).symm ▸ h.reflect
  have href : s.card ≤ 2 * r.card := by
    refine Finset.card_le_mul_card_image_of_maps_to hf 2 ?_
    intro y _
    calc
      _ ≤ ({y, N-y} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
        have h := (hs x hx).lt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        unfold f at he
        omega
      _ ≤ 2 := by
        by_cases e : y = N-y
        · rw [← e]; simp
        · simp [e]
  let T := u + δ * log (N : ℝ)
  let g := bin (exp T)
  have hg (a : ℕ) (ha : a ∈ r) : g a ∈ Finset.range (g N + 1) := by
    rw [Finset.mem_range]
    have hx := (Finset.mem_filter.mp ha).2.1
    exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (log_le_log (by exact_mod_cast hx.pos) (by exact_mod_cast hx.lt.le)) (exp_pos T).le))
  rw [mul_assoc]
  refine href.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← Finset.card_range (g N + 1)]
  refine Finset.card_le_mul_card_image_of_maps_to hg k ?_
  intro b _
  refine hN u _ b ?_
  intro x hx
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hs'⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨hl, hs', he⟩

end Goldbach.SplitFamily
