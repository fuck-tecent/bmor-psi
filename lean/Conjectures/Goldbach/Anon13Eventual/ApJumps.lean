import Conjectures.Goldbach.Anon13Eventual.ApQDefs
import Conjectures.Goldbach.Anon13Eventual.ApInfinity

namespace AP.Q
open Filter Polynomial Finset
open scoped Topology

variable {p : Polynomial ℝ} {R L : ℝ → ℤ}

/-- A root-free interval identifies the two signs facing into it. -/
private theorem signs_agree {a b : ℝ} (hab : a < b)
    (hgap : ∀ x ∈ Set.Ioo a b, p.eval x ≠ 0)
    (hR : ∀ᶠ y in 𝓝[>] a, sg (p.eval y) = R a)
    (hL : ∀ᶠ y in 𝓝[<] b, sg (p.eval y) = L b) : R a = L b := by
  have hpos {u v : ℝ} (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b)
      (h : 0 < p.eval u) : 0 < p.eval v := by
    by_contra! h'
    obtain ⟨x,hx,he⟩ := isPreconnected_Ioo.intermediate_value hv hu p.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p.eval v) (p.eval u) from ⟨h', h.le⟩)
    exact hgap x hx he
  obtain ⟨u, hu, eu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and hR).exists
  obtain ⟨v, hv, ev⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and hL).exists
  rw [← eu, ← ev, sg, sg, ite_eq_right (hgap u hu), ite_eq_right (hgap v hv)]
  exact if_congr ⟨hpos hu hv, hpos hv hu⟩ rfl rfl

private theorem sum_between (hR : ∀ x, ∀ᶠ y in 𝓝[>] x, sg (p.eval y) = R x)
    (hL : ∀ x, ∀ᶠ y in 𝓝[<] x, sg (p.eval y) = L x)
    (S : Finset ℝ) {a b : ℝ} (hab : a < b)
    (hs : ∀ x, x ∈ S ↔ x ∈ Set.Ioo a b ∧ p.eval x = 0) :
    (∑ x ∈ S, (R x - L x)) = L b - R a := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    have hgap : ∀ x ∈ Set.Ioo a b, p.eval x ≠ 0 :=
      fun x hx he => notMem_empty x ((hs x).mpr ⟨hx,he⟩)
    rw [sum_empty, signs_agree hab hgap (hR a) (hL b), sub_self]
  | insert c S hmax ih =>
    have hc := ((hs c).mp (mem_insert_self c S)).1
    have hm : c ∉ S := fun hx => lt_irrefl _ (hmax c hx)
    have hgap : ∀ x ∈ Set.Ioo c b, p.eval x ≠ 0 := by
      intro x hx he
      have hmem := (hs x).mpr ⟨⟨hc.1.trans hx.1, hx.2⟩, he⟩
      exact (hmax x (mem_of_mem_insert_of_ne hmem hx.1.ne')).not_ge hx.1.le
    have hs' : ∀ x, x ∈ S ↔ x ∈ Set.Ioo a c ∧ p.eval x = 0 := by
      intro x
      constructor
      · intro hx
        obtain ⟨hu,he⟩ := (hs x).mp (mem_insert_of_mem hx)
        exact ⟨⟨hu.1, hmax x hx⟩, he⟩
      · rintro ⟨hx,he⟩
        exact mem_of_mem_insert_of_ne ((hs x).mpr ⟨⟨hx.1, hx.2.trans hc.2⟩,he⟩) hx.2.ne
    rw [sum_insert hm, ih hc.1 hs', signs_agree hc.2 hgap (hR c) (hL b)]
    abel

theorem sum_jumps (p : Polynomial ℝ) (hp : p ≠ 0) (R L : ℝ → ℤ)
    (hR : ∀ x, ∀ᶠ y in 𝓝[>] x, sg (p.eval y) = R x)
    (hL : ∀ x, ∀ᶠ y in 𝓝[<] x, sg (p.eval y) = L x) :
    (∑ x ∈ p.roots.toFinset, (R x - L x)) = infSign p true - infSign p false := by
  obtain ⟨lo,hlo⟩ := eventually_atBot.mp
    (show ∀ᶠ x in atBot, sg (p.eval x) = infSign p false from infSign_eventually p false)
  obtain ⟨hi,hhi⟩ := eventually_atTop.mp
    (show ∀ᶠ x in atTop, sg (p.eval x) = infSign p true from infSign_eventually p true)
  have hl : ∀ᶠ a in atBot, ∀ x ∈ p.roots.toFinset, a < x :=
    (eventually_all_finset _).mpr fun x _ => eventually_lt_atBot x
  have hr : ∀ᶠ b in atTop, ∀ x ∈ p.roots.toFinset, x < b :=
    (eventually_all_finset _).mpr fun x _ => eventually_gt_atTop x
  obtain ⟨a, ha, hal⟩ := (hl.and (eventually_lt_atBot lo)).exists
  obtain ⟨b, hb, hbh, hab⟩ := (hr.and
    ((eventually_gt_atTop hi).and (eventually_gt_atTop a))).exists
  have hs (x : ℝ) : x ∈ p.roots.toFinset ↔ x ∈ Set.Ioo a b ∧ p.eval x = 0 := by
    have hroot : x ∈ p.roots.toFinset ↔ p.eval x = 0 :=
      Multiset.mem_toFinset.trans (mem_roots hp)
    exact ⟨fun hx => ⟨⟨ha x hx,hb x hx⟩,hroot.mp hx⟩, fun hx => hroot.mpr hx.2⟩
  obtain ⟨u, hu, eu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hal)).and (hR a)).exists
  obtain ⟨v, hv, ev⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hbh)).and (hL b)).exists
  rw [sum_between hR hL _ hab hs, ← eu, ← ev, hlo u hu.2.le, hhi v hv.1.le]

end AP.Q
