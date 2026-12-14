import Mathlib

theorem Conjectures.FiveFlow.WallSize : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    (Closed t h → ∀ d f a S, Private d f → a ≠ 0 → Wall d f a S → 5 ∣ (Rim d S).card ∧ 5 ≤ (Rim d S).card)) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Circ Private Rim Wall hc d f a S hp ha hw
  obtain ⟨hf, hz⟩ := hp
  obtain ⟨hd, htd, hwall⟩ := hw
  have hfd : f d = 0 := (hz d).mpr rfl
  have hmem : d ∈ Cut t h S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g => htd (g.mpr hd)⟩
  let F (e : E) : K := if t e ∈ S then f e else -f e
  have hsum : (∑ e ∈ Rim d S, F e) = 0 := by
    calc
      _ = ∑ e ∈ Cut t h S, F e := by
        simpa [F, hfd] using Finset.sum_erase_add (Cut t h S) F hmem
      _ = ∑ e, ∑ v ∈ S, ((if t e = v then f e else 0) -
          (if h e = v then f e else 0)) := by
        change (∑ e ∈ Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S)), F e) = _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro e _
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [F, ht, hh]
      _ = ∑ v ∈ S, BI t h f v := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun v _ => hf v
  have hmul : ((Rim d S).card : ZMod 5) * (-a) = 0 := by
    calc
      _ = ∑ _e ∈ Rim d S, (-a) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e ∈ Rim d S, F e := Finset.sum_congr rfl fun e he => (hwall e he).symm
      _ = 0 := hsum
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz' : ((Rim d S).card : ZMod 5) = 0 := (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr ha)
  have hdv : 5 ∣ (Rim d S).card := (ZMod.natCast_eq_zero_iff _ _).mp hz'
  refine ⟨hdv, Nat.le_of_dvd ?_ hdv⟩
  have hcard : (Rim d S).card + 1 = (Cut t h S).card :=
    Finset.card_erase_add_one hmem
  have hn := hc S
  omega
