import Mathlib

namespace RingCheck

def order (i : ℕ) : ℕ :=
  ([0,11,12,14,4,2,9,7,8,6,13,5,15,1,3,10] : List ℕ)[i]?.getD 0

def same (x i : ℕ) : Prop := x / 2^(order i) % 2 = 62751 / 2^(order i) % 2
instance (x i) : Decidable (same x i) := by unfold same;infer_instance

def test (x : ℕ) : Bool :=
  if (List.range 16).all (fun i => decide (same x i ∨ same x ((i+1) % 16))) then
    decide ((2*x+1).minFac ≠ 2*x+1 ∨ (460532-(2*x+1)).minFac ≠ 460532-(2*x+1))
  else true

def run (d a : ℕ) : Bool := match d with
  | 0 => test a
  | k+1 => run k a && run k (a+2^k)

lemma get {d a : ℕ} (v : run d a = true) (x : ℕ)
    (l : a ≤ x) (r : x < a+2^d) : test x = true := by
  induction d generalizing a with
  | zero =>
    rw [show x=a by norm_num at r; omega]
    exact v
  | succ d ih =>
    change (run d a && run d (a+2^d)) = true at v
    rw [Bool.and_eq_true] at v
    rw [pow_succ] at r
    by_cases h : x < a+2^d
    · exact ih v.1 l h
    · exact ih v.2 (by omega) (by omega)

theorem block0 : run 12 0 = true := by decide +kernel
theorem block1 : run 12 4096 = true := by decide +kernel
theorem block2 : run 12 8192 = true := by decide +kernel
theorem block3 : run 12 12288 = true := by decide +kernel
theorem block4 : run 12 16384 = true := by decide +kernel
theorem block5 : run 12 20480 = true := by decide +kernel
theorem block6 : run 12 24576 = true := by decide +kernel
theorem block7 : run 12 28672 = true := by decide +kernel
theorem block8 : run 12 32768 = true := by decide +kernel
theorem block9 : run 12 36864 = true := by decide +kernel
theorem block10 : run 12 40960 = true := by decide +kernel
theorem block11 : run 12 45056 = true := by decide +kernel
theorem block12 : run 12 49152 = true := by decide +kernel
theorem block13 : run 12 53248 = true := by decide +kernel
theorem block14 : run 12 57344 = true := by decide +kernel
theorem block15 : run 12 61440 = true := by decide +kernel

theorem complete (x : ℕ) (hx : x < 65536) : test x = true := by
  by_cases h0 : x < 4096
  · exact get block0 x (by omega) (by norm_num; omega)
  by_cases h1 : x < 8192
  · exact get block1 x (by omega) (by norm_num; omega)
  by_cases h2 : x < 12288
  · exact get block2 x (by omega) (by norm_num; omega)
  by_cases h3 : x < 16384
  · exact get block3 x (by omega) (by norm_num; omega)
  by_cases h4 : x < 20480
  · exact get block4 x (by omega) (by norm_num; omega)
  by_cases h5 : x < 24576
  · exact get block5 x (by omega) (by norm_num; omega)
  by_cases h6 : x < 28672
  · exact get block6 x (by omega) (by norm_num; omega)
  by_cases h7 : x < 32768
  · exact get block7 x (by omega) (by norm_num; omega)
  by_cases h8 : x < 36864
  · exact get block8 x (by omega) (by norm_num; omega)
  by_cases h9 : x < 40960
  · exact get block9 x (by omega) (by norm_num; omega)
  by_cases h10 : x < 45056
  · exact get block10 x (by omega) (by norm_num; omega)
  by_cases h11 : x < 49152
  · exact get block11 x (by omega) (by norm_num; omega)
  by_cases h12 : x < 53248
  · exact get block12 x (by omega) (by norm_num; omega)
  by_cases h13 : x < 57344
  · exact get block13 x (by omega) (by norm_num; omega)
  by_cases h14 : x < 61440
  · exact get block14 x (by omega) (by norm_num; omega)
  by_cases h15 : x < 65536
  · exact get block15 x (by omega) (by norm_num; omega)
  omega

end RingCheck

open RingCheck


theorem Conjectures.Cuts.Refuted3154d378ab31b2af875487e : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let b := k-2
        let ok := fun x : ℕ => Nat.Prime (2*x+1) ∧ Nat.Prime (n-(2*x+1))
        let I := Finset.range b
        let bit := fun x i : ℕ => x / 2^i % 2
        ∀ f : ℕ → ℕ, Set.InjOn f (I : Set ℕ) → (∀ j ∈ I, f j < b) →
          ∀ y : ℕ, y < 2^b →
            ∃ x : ℕ, x < 2^b ∧ ok x ∧ ∀ j ∈ I,
              bit x (f j) = bit y (f j) ∨
              bit x (f ((j+1) % b)) = bit y (f ((j+1) % b))) := by
  intro h
  have inj : Set.InjOn order (↑(Finset.range 16) : Set ℕ) := by
    have t : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, order i = order j → i = j := by
      decide +kernel
    exact fun i hi j hj => t i hi j hj
  have bd : ∀ j ∈ Finset.range 16, order j < 16 := by decide +kernel
  obtain ⟨x,hx,⟨p,q⟩,hbit⟩ := h 18 (by decide) 460532 (by decide) (by decide) (by decide)
    order inj bd 62751 (by decide)
  have ht := RingCheck.complete x hx
  have eq : (List.range 16).all (fun i => decide (same x i ∨ same x ((i+1) % 16))) = true := by
    rw [List.all_eq_true]
    intro i hi
    exact decide_eq_true (hbit i (Finset.mem_range.mpr (List.mem_range.mp hi)))
  rw [test,ite_eq_left eq,decide_eq_true_eq] at ht
  exact ht.elim (fun r => r p.minFac_eq) (fun r => r q.minFac_eq)
