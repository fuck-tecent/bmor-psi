import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

theorem Conjectures.LonelyRunner.Grid443WindowCountAndPhaseReflection : (by
  classical
  exact
    let S : ZMod 443 → ZMod 443 → Finset (ZMod 443) := fun d v =>
      Finset.univ.filter (fun x => (d * x - v).val < 43)
    let U := fun s t => S 1 0 ∪ S 133 s ∪ S 165 t
    ∀ s t : ZMod 443,
      let a := 42 * 132 - s
      let b := 42 * 164 - t
      (U s t).card = (U a b).card ∧
      ∀ d : ZMod 443, d ≠ 0 → ∀ v : ZMod 443,
        let J := (U s t ∩ S d v).card
        J = (((U s t).image (fun x => d * x)) ∩ S 1 v).card ∧
        J = (U a b ∩ S d (42 * (d - 1) - v)).card) := by
  classical
  intro S U s t a b
  have reflect (x : ZMod 443) (hx : x.val < 43) : (42 - x).val < 43 := by
    have hv : (42 : ZMod 443).val = 42 := by decide
    rw [ZMod.val_sub (by omega : x.val ≤ (42 : ZMod 443).val), hv]
    omega
  have mem (x d v : ZMod 443) : x ∈ S d v ↔ (d*x-v).val < 43 := by
    simp [S]
  have flip (x d v : ZMod 443) :
      x ∈ S d v ↔ 42 - x ∈ S d (42 * (d - 1) - v) := by
    rw [mem, mem, show d * (42 - x) - (42 * (d - 1) - v) = 42 - (d*x-v) by ring]
    exact ⟨reflect _, fun h => by simpa only [sub_sub_cancel] using reflect _ h⟩
  have hu (x : ZMod 443) : x ∈ U s t ↔ 42 - x ∈ U a b := by
    have h1 := flip x 1 0
    have h2 := flip x 133 s
    have h3 := flip x 165 t
    rw [show 42 * ((1 : ZMod 443) - 1) - 0 = 0 by ring] at h1
    rw [show (133 : ZMod 443) - 1 = 132 by decide] at h2
    rw [show (165 : ZMod 443) - 1 = 164 by decide] at h3
    simp only [U, Finset.mem_union, a, b, h1, h2, h3]
  have eqcard (P Q : Finset (ZMod 443)) (he : ∀ x, x ∈ P ↔ 42 - x ∈ Q) :
      P.card = Q.card := by
    refine Finset.card_bij (fun x _ => 42 - x) (fun x hx => (he x).mp hx)
      (fun _ _ _ _ h => sub_right_injective h) ?_
    intro y hy
    exact ⟨42 - y, (he _).mpr (by simpa only [sub_sub_cancel]), sub_sub_cancel _ _⟩
  refine ⟨eqcard _ _ hu, ?_⟩
  intro d hd v J
  constructor
  · have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
    have hi : Function.Injective (fun x : ZMod 443 => d * x) :=
      fun _ _ h => mul_left_cancel₀ hd h
    refine Finset.card_bij (fun x _ => d * x) ?_ (fun _ _ _ _ h => hi h) ?_
    · intro x hx
      obtain ⟨hxU,hxs⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x,hxU,rfl⟩,
        (mem _ _ _).mpr (by simpa only [one_mul] using (mem _ _ _).mp hxs)⟩
    · intro y hy
      obtain ⟨hyU,hys⟩ := Finset.mem_inter.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyU
      exact ⟨x, Finset.mem_inter.mpr ⟨hx,
        (mem _ _ _).mpr (by simpa only [one_mul] using (mem _ _ _).mp hys)⟩, rfl⟩
  · apply eqcard
    intro x
    rw [Finset.mem_inter, Finset.mem_inter, hu, flip x d v]
