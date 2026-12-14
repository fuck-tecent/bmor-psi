import Conjectures.Erdos.P838.TreeTrace

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {C : Setup} {X Y : State} {a a' : Trace} {B : Finset ℕ} {i : Pt}
    {Z : Sensor X} {r : ℕ} {A : Plan X} {F : Finset CutBit}

structure Trial (C : Setup) (Z : Sensor X) (r : ℕ) (A : Plan X) (F : Finset CutBit) : Prop where
  mem : r ∈ C.I
  lift : ∀ i ∈ X.s, ∀ j ∈ X.s, Poset.cellOrder (A.f i) (A.f j) → C.rev r i j
  shrink : ∀ o ∈ Z.obs, ∀ i ∈ (Z.step o).s, ∀ j ∈ (Z.step o).s, C.rel r i j → A.f i = A.f j
  paid : ∀ o ∈ Z.obs, ∀ i ∈ (Z.step o).s, A.charge i ≤ posteriorGain X (Z.step o) i
  small : F.card ≤ 2*C.m
  bit : ∀ b ∈ F, C.d.isBit b ∧ b.1 = r
  separates : ∀ i ∈ X.s, ∀ j ∈ X.s, A.f i ≠ A.f j ↔ ∃ b ∈ F, b.2 i ≠ b.2 j
  cells : A.cells.card ≤ C.m^2
  cal : A.Calibrated Z

namespace Trace

lemma idle_total (a : Trace) (B : Finset ℕ) (i : Pt) : a.idle.total B i = a.total B i := by
  simp [idle,total,edit]

lemma push_total (a : Trace) (C : Setup) (A : Plan X) (r : ℕ) (F : Finset CutBit)
    (B : Finset ℕ) (i : Pt) :
    (a.push C A r F).total B i = a.total B i + (if r ∈ B then A.charge i else 0) := by
  simp [total,push,edit,sum_add_distrib,sum_ite_eq']

lemma push_ρ (a : Trace) (C : Setup) (A : Plan X) (r : ℕ) (F : Finset CutBit)
    (B : Finset ℕ) (hi : i ∈ X.s)
    (h : a.ρ B (a.W B i) = Real.exp (a.total B i - C.p*C.N - C.p*C.η)) :
    (a.push C A r F).ρ B ((a.push C A r F).W B i) =
      Real.exp ((a.push C A r F).total B i - C.p*C.N - C.p*C.η) := by
  rw [push_total]
  by_cases hr : r ∈ B
  · simp only [push,ite_eq_left hr,save,Plan.extend,h,Plan.charge]
    rw [show a.total B i + -Real.log (A.a (A.f i)) - C.p*C.N - C.p*C.η =
      (a.total B i - C.p*C.N - C.p*C.η) - Real.log (A.a (A.f i)) by ring,
      Real.exp_sub _ (Real.log (A.a (A.f i))),Real.exp_log (A.positive (A.mem hi))]
  · simp only [push,ite_eq_right hr,add_zero,h]

lemma bal_eq (h : a'.total C.I i = a.total C.I i + A.charge i) (Y : State) :
    a'.bal C Y i = a.bal C X i + posteriorGain X Y i - A.charge i := by
  unfold bal posteriorGain
  rw [h]
  ring

lemma ok_of_edit {w : ℕ → Pt → ℝ} (ht : a'.t = a.t+1) (hz : a'.z = a.edit w)
    (h : a'.ok C i B) : a.ok C i B := by
  intro k hk
  have hu := h k (by omega)
  simpa only [hz,edit,ite_eq_left hk] using hu

end Trace

namespace Ready
variable {o : Event}

lemma mono_edit (h : Ready C X a) {w : ℕ → Pt → ℝ} (hi : i ∈ X.s) (hr : r ∈ C.I)
    (hp : 0 ≤ w r i) (k l : ℕ) (hkl : k ≤ l) :
    a.edit w k r i ≤ a.edit w l r i := by
  unfold Trace.edit
  split_ifs with hk hl hl
  · exact h.mono i hi r hr k l hkl hl
  · exact (h.mono i hi r hr k _ hk le_rfl).trans (le_add_of_nonneg_right hp)
  · exact (hk (hkl.trans hl)).elim
  · exact le_rfl

lemma nn_edit (h : Ready C X a) {w : ℕ → Pt → ℝ} (hi : i ∈ X.s) (hr : r ∈ C.I)
    (hp : 0 ≤ w r i) (k : ℕ) : 0 ≤ a.edit w k r i := by
  unfold Trace.edit
  split_ifs with hk
  · exact h.nonneg i hi r hr k hk
  · exact add_nonneg (h.nonneg i hi r hr _ le_rfl) hp

lemma idle (h : Ready C X a) (hs : Y.s ⊆ X.s) (hp : ∀ i ∈ Y.s, 0 ≤ posteriorGain X Y i) :
    Ready C Y a.idle := by
  have hb (i : Pt) (hi : i ∈ Y.s) : a.bal C X i ≤ a.idle.bal C Y i := by
    rw [Trace.bal,Trace.bal,Trace.idle_total]
    have hh := hp i hi
    unfold posteriorGain at hh
    linarith only [hh]
  refine ⟨hs.trans h.sub,?_,?_,fun i hi => (h.bal i (hs hi)).trans (hb i hi),?_,?_,h.bits,
    fun b hb i hi j hj => h.rigid b hb i (hs hi) j (hs hj),
    fun B hB i hi j hj => h.distinguish B hB i (hs hi) j (hs hj),
    ?_,?_⟩
  · exact fun i hi r hr k l hk _ => h.mono_edit (w := fun _ _ => 0) (hs hi) hr le_rfl k l hk
  · exact fun i hi r hr k _ => h.nn_edit (w := fun _ _ => 0) (hs hi) hr le_rfl k
  · intro r hr i hi j hj he
    simpa [Trace.idle,Trace.edit] using h.same r hr _ (hs hi) _ (hs hj) he
  · exact h.size.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · intro B hB i hi
    rw [Trace.idle_total]
    exact h.factor B hB i (hs hi)
  · intro B hB i hi hb' hok
    exact h.screen _ hB i (hs hi) ((hb i hi).trans hb')
      (Trace.ok_of_edit (a := a) (a' := a.idle) (w := fun _ _ => 0) rfl rfl hok)

lemma push (h : Ready C X a) (t : Trial C Z r A F) (ho : o ∈ Z.obs) :
    Ready C (Z.step o) (a.push C A r F) := by
  let Y := Z.step o
  let a' := a.push C A r F
  have hs : Y.s ⊆ X.s := Z.smaller o ho
  have hb (i : Pt) (hi : i ∈ Y.s) : a.bal C X i ≤ a'.bal C Y i := by
    have he : a'.total C.I i = a.total C.I i + A.charge i := by
      rw [Trace.push_total,ite_eq_left t.mem]
    rw [Trace.bal_eq he]
    linarith only [t.paid o ho i hi]
  let z := fun s i => if s = r then A.charge i else 0
  have hn (i : Pt) (hi : i ∈ Y.s) (s : ℕ) : 0 ≤ z s i := by
    dsimp [z]
    split_ifs
    · exact A.charge_nonneg (hs hi)
    · exact le_rfl
  refine ⟨hs.trans h.sub,
    fun i hi s hr k l hk _ => h.mono_edit (hs hi) hr (hn i hi s) k l hk,
    fun i hi s hr k _ => h.nn_edit (hs hi) hr (hn i hi s) k,
    fun i hi => (h.bal i (hs hi)).trans (hb i hi),?_,?_,?_,?_,?_,
    fun B hB i hi => a.push_ρ C A r F B (hs hi) (h.factor B hB i (hs hi)),?_⟩
  · intro s hr i hi j hj he
    have hx := h.same _ hr _ (hs hi) _ (hs hj) he
    by_cases hs' : s = r
    · subst s
      simp [Trace.push,Trace.edit,hx,Plan.charge,t.shrink o ho i hi j hj he]
    · simp [Trace.push,Trace.edit,hx,hs']
  · change (a.J ∪ F).card ≤ 2*C.m*(a.t+1)
    rw [mul_add,mul_one]
    exact (card_union_le _ _).trans (Nat.add_le_add h.size t.small)
  · intro b hb
    exact (mem_union.mp hb).elim (h.bits b) (fun hh => (t.bit b hh).1)
  · intro b hb i hi j hj he
    rcases mem_union.mp hb with hb|hb
    · exact h.rigid b hb _ (hs hi) _ (hs hj) he
    rw [(t.bit _ hb).2] at he
    by_contra hne
    exact ((t.separates _ (hs hi) _ (hs hj)).mpr ⟨b,hb,hne⟩) (t.shrink _ ho _ hi _ hj he)
  · intro B hB i hi j hj he
    have old (hh : a.W B i ≠ a.W B j) :
        ∃ b ∈ a.J ∪ F, b.1 ∈ B ∧ b.2 i ≠ b.2 j := by
      obtain ⟨b,hb,h1,h2⟩ := h.distinguish _ hB i (hs hi) j (hs hj) hh
      exact ⟨b,mem_union_left _ hb,h1,h2⟩
    by_cases hr : r ∈ B
    · by_cases hc : A.f i = A.f j
      · apply old
        intro hh
        exact he (by simp [Trace.push,hr,save,hc,hh])
      obtain ⟨b,hb,hne⟩ := (t.separates _ (hs hi) _ (hs hj)).mp hc
      exact ⟨b,mem_union_right _ hb,(t.bit _ hb).2.symm ▸ hr,hne⟩
    · exact old (by simpa [Trace.push,hr] using he)
  · intro B hB i hi hb' hok
    have hx := Trace.ok_of_edit (a' := a') (a := a) (w := z) rfl rfl hok
    have hh := (hb i hi).trans hb'
    have hm := h.screen _ hB i (hs hi) hh hx
    by_cases hr : r ∈ B
    · simp only [Trace.push,ite_eq_left hr,Plan.screen,mem_filter]
      exact ⟨hm,h.test_ok hB (hs hi) hh hx⟩
    · simpa only [Trace.push,ite_eq_right hr] using hm

end Ready
end Erdos838.Tree
