import Conjectures.Goldbach.Anon13Eventual.ApQDefs
import Conjectures.Goldbach.Anon13Eventual.ApInfinity

namespace AP.Q
open Filter Polynomial Finset

private theorem fits_on_gap {e : Env} {ts : Tests} {p : Polynomial ℝ}
    (hcov : ∀ t ∈ ts, uv e t.1 ≠ 0 → uv e t.1 ∣ p)
    {s : Set ℝ} (hc : IsPreconnected s) (hg : ∀ u ∈ s, p.eval u ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hf : Fits e ts x) : Fits e ts y := by
  intro t ht
  rw [← hf t ht]
  by_cases hz : uv e t.1 = 0
  · simp [hz]
  let q := uv e t.1
  have hn (u : ℝ) (hu : u ∈ s) : q.eval u ≠ 0 := by
    intro he
    exact hg u hu (IsRoot.dvd (show q.IsRoot u from he) (hcov t ht hz))
  have hpos {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (h : 0 < q.eval u) : 0 < q.eval v := by
    by_contra! h'
    obtain ⟨r,hr,he⟩ := hc.intermediate_value hv hu q.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q.eval v) (q.eval u) from ⟨h',h.le⟩)
    exact hn r hr he
  change sg (q.eval y) = sg (q.eval x)
  rw [sg, sg, ite_eq_right (hn y hy), ite_eq_right (hn x hx)]
  exact if_congr ⟨hpos hy hx, hpos hx hy⟩ rfl rfl

private theorem fits_end (e : Env) (ts : Tests) (b : Bool) :
    (∀ t ∈ ts, infSign (uv e t.1) b = t.2) ↔
      ∀ᶠ x : ℝ in (if b then atTop else atBot), Fits e ts x := by
  let l : Filter ℝ := if b then atTop else atBot
  have : l.NeBot := by cases b <;> simp [l] <;> infer_instance
  have hs : ∀ᶠ x in l, ∀ t ∈ ts, sg ((uv e t.1).eval x) = infSign (uv e t.1) b :=
    (eventually_all_finite ts.finite_toSet).mpr fun t _ => infSign_eventually (uv e t.1) b
  constructor
  · intro h
    exact hs.mono fun _ hx t ht => (hx t ht).trans (h t ht)
  · intro h
    obtain ⟨x,hx,hf⟩ := (hs.and h).exists
    exact fun t ht => (hx t ht).symm.trans (hf t ht)

/-- Every bounded component between successive roots contains a derivative
root. On the two unbounded sides the signs agree with their end values. -/
theorem samples (e : Env) (ts : Tests) (p : Polynomial ℝ) (hp : p ≠ 0)
    (hcov : ∀ t ∈ ts, uv e t.1 ≠ 0 → uv e t.1 ∣ p) :
    (∃ x, Fits e ts x) ↔
      (∃ b : Bool, ∀ t ∈ ts, infSign (uv e t.1) b = t.2) ∨
      ∃ x ∈ (p * derivative p).roots.toFinset, Fits e ts x := by
  constructor
  · rintro ⟨x,hf⟩
    let S := p.roots.toFinset
    have hs (u : ℝ) : u ∈ S ↔ p.eval u = 0 := Multiset.mem_toFinset.trans (mem_roots hp)
    let L := S.filter (· ≤ x)
    let R := S.filter (x ≤ ·)
    by_cases hl : L.Nonempty
    case neg =>
      refine Or.inl ⟨false,(fits_end e ts false).mpr ?_⟩
      have hgap : ∀ u ∈ Set.Iic x, p.eval u ≠ 0 :=
        fun u hu he => hl ⟨u,mem_filter.mpr ⟨(hs u).mpr he,hu⟩⟩
      exact (eventually_le_atBot x).mono fun _ hu =>
        fits_on_gap hcov isPreconnected_Iic hgap Set.self_mem_Iic hu hf
    by_cases hr : R.Nonempty
    case neg =>
      refine Or.inl ⟨true,(fits_end e ts true).mpr ?_⟩
      have hgap : ∀ u ∈ Set.Ici x, p.eval u ≠ 0 :=
        fun u hu he => hr ⟨u,mem_filter.mpr ⟨(hs u).mpr he,hu⟩⟩
      exact (eventually_ge_atTop x).mono fun _ hu =>
        fits_on_gap hcov isPreconnected_Ici hgap Set.self_mem_Ici hu hf
    let a := L.max' hl
    let b := R.min' hr
    obtain ⟨ha,hax⟩ := mem_filter.mp (L.max'_mem hl)
    obtain ⟨hb,hxb⟩ := mem_filter.mp (R.min'_mem hr)
    have hpa : p.eval a = 0 := (hs a).mp ha
    have hpb : p.eval b = 0 := (hs b).mp hb
    have hd : derivative p ≠ 0 := by
      intro hd
      have he := eq_C_of_derivative_eq_zero hd
      rw [he,eval_C] at hpa
      exact hp (he.trans (by rw [hpa,map_zero]))
    have hroot (u : ℝ) : u ∈ (p * derivative p).roots.toFinset ↔
        p.eval u = 0 ∨ (derivative p).eval u = 0 := by
      rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hp hd), IsRoot, eval_mul, mul_eq_zero]
    right
    by_cases hx : p.eval x = 0
    · exact ⟨x,(hroot x).mpr (.inl hx),hf⟩
    have hx' : x ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hax (fun he => hx (he ▸ hpa)),
       lt_of_le_of_ne hxb (fun he => hx (he.symm ▸ hpb))⟩
    have hgap : ∀ u ∈ Set.Ioo a b, p.eval u ≠ 0 := by
      intro u hu he
      rcases le_total u x with hu' | hu'
      · exact hu.1.not_ge (L.le_max' u (mem_filter.mpr ⟨(hs u).mpr he,hu'⟩))
      · exact hu.2.not_ge (R.min'_le u (mem_filter.mpr ⟨(hs u).mpr he,hu'⟩))
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_zero (hx'.1.trans hx'.2) p.continuous.continuousOn
      (hpa.trans hpb.symm)
    rw [p.deriv] at he
    exact ⟨u,(hroot u).mpr (.inr he),fits_on_gap hcov isPreconnected_Ioo hgap hx' hu hf⟩
  · rintro (⟨b,hb⟩ | ⟨x,_,hx⟩)
    · have : (if b then (atTop : Filter ℝ) else atBot).NeBot := by
        cases b <;> simp <;> infer_instance
      exact ((fits_end e ts b).mp hb).exists
    · exact ⟨x,hx⟩

end AP.Q
