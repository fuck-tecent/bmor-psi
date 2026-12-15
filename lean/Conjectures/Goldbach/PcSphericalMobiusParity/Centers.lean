import Conjectures.Goldbach.PcSphericalMobiusParity.Shell
import Conjectures.Goldbach.PcSphericalMobiusParity.Marks

open Finset
noncomputable section
namespace SpherePC

variable {h : ℕ}

theorem recenter {K t : ℕ} {J : Finset (Fin h)} {o : Fin h → ℕ}
    (ho : ∀ i, o i ≤ K) (ht : t ≤ J.card) (hhalf : K ≠ 1 → t ≤ J.card/2) :
    let s := if K = 1 then min t (J.card-t) else t
    2*s ≤ J.card ∧ ∃ v : Fin h → ℕ, (∀ i, v i ≤ K) ∧ shell K J o t = shell K J v s := by
  intro s
  by_cases hx : K = 1
  · subst K
    rw [show s = min t (J.card-t) from ite_eq_left rfl]
    refine ⟨by omega,?_⟩
    by_cases hh : t ≤ J.card-t
    · exact ⟨o,ho,by rw [min_eq_left hh]⟩
    let v := fun i => if i ∈ J then 1-o i else o i
    refine ⟨v,fun i => by unfold v; have := ho i; split <;> omega,?_⟩
    rw [min_eq_right (by omega)]
    apply filter_congr
    intro r hr
    have hf : flips J v r = J.filter (fun i => ¬r i ≠ o i) := by
      apply filter_congr
      intro i hi
      have hr' := mem_range.mp (mem.mp hr i)
      have ho' := ho i
      rw [show v i = 1-o i from ite_eq_left hi]
      omega
    have hc := card_filter_add_card_filter_not (s := J) (fun i => r i ≠ o i)
    rw [← hf] at hc
    have he : (∀ i ∉ J, r i = o i) ↔ (∀ i ∉ J, r i = v i) := by
      exact forall_congr' fun i => forall_congr' fun hi => by simp [v,hi]
    rw [he]
    change (flips J o r).card + (flips J v r).card = _ at hc
    exact and_congr_right fun _ => by omega
  · rw [show s = t from ite_eq_right hx]
    exact ⟨by have := hhalf hx; omega,o,ho,rfl⟩

theorem dense {J : Finset (Fin h)}
    (hs : (1 - (1/100000:ℝ)) * h ≤ J.card) :
    h ≤ J.card + h/100000 := by
  have hu : 99999 * h ≤ 100000 * J.card := by
    exact_mod_cast (show 99999 * (h:ℝ) ≤ 100000 * J.card by linarith)
  omega

theorem blocks (a : Cfg h) (hh : 200000 ≤ h) (hs : h ≤ a.J.card + h/100000) :
    Nonempty (Blocks a) := by
  let j : Fin h := ⟨0,by omega⟩
  let U := a.J.erase j
  have hu : a.J.card ≤ U.card + 1 := by
    by_cases hj : j ∈ a.J
    · rw [show U.card = a.J.card-1 from card_erase_of_mem hj]; omega
    · simp [U,erase_eq_of_notMem hj]
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show h/100000 ≤ U.card by omega)
  have ht := le_card_sdiff A U
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show h/100000 ≤ (U \ A).card by omega)
  have hB' := hB.trans sdiff_subset
  refine ⟨⟨A,B,hA.trans (erase_subset ..),hB'.trans (erase_subset ..),?_,
    disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp (hB hj)).2 hi),by omega,by omega,?_⟩⟩
  · intro i hi
    have hn := (mem_erase.mp ((union_subset hA hB') hi)).1
    exact Nat.pos_of_ne_zero (fun he => hn (Fin.ext he))
  · have h1 := le_card_sdiff (A ∪ B) a.J
    have h2 := card_union_le A B
    omega

theorem probability {s n : ℕ} (hp : 1 ≤ s) (hn : 2*s ≤ n) :
    let p := (s:ℝ)/n
    0 < p ∧ p ≤ 1/2 ∧ (n:ℝ)*p = s := by
  intro p
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 2*(s:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos (Nat.cast_pos.mpr hp) hn',(div_le_iff₀ hn').mpr (by linarith),
    mul_div_cancel₀ _ hn'.ne'⟩

end SpherePC
