import Mathlib

theorem Conjectures.TwinPrimes.Edge168Wheel : (by
  classical
  exact
    let H : Finset ℕ := {0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168}
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∃ n : ℕ, ∀ h ∈ H, Nat.Coprime (n+h) (∏ p ∈ P, p)) := by
  classical
  intro H P hP
  have hHcard : H.card = 37 := by decide
  have htab : ∀ p : Fin 38, Nat.Prime (p : ℕ) → ∃ r : Fin (p : ℕ), ∀ h ∈ H, ((r : ℕ) + h) % (p : ℕ) ≠ 0 := by decide
  have hex : ∀ p ∈ P, ∃ r : ℕ, ∀ h ∈ H, (r + h) % p ≠ 0 := by
    intro p hp
    have hpp : Nat.Prime p := hP p hp
    by_cases hsmall : p ≤ 37
    · have hplt : p < 38 := by omega
      let p' : Fin 38 := ⟨p, hplt⟩
      have htab' := htab p' (by simpa using hpp)
      obtain ⟨r, hr⟩ := htab'
      exact ⟨(r : ℕ), fun h hh => hr h hh⟩
    · have hp38 : 38 ≤ p := by omega
      by_contra hno
      push_neg at hno
      haveI : NeZero p := ⟨by omega⟩
      have hsurj : Function.Surjective (fun h : ↥H => -(((h : ℕ) : ZMod p))) := by
        intro r
        obtain ⟨h, hhH, hhmod⟩ := hno r.val
        refine ⟨⟨h, hhH⟩, ?_⟩
        have h0 : ((r.val + h : ℕ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_mod (r.val + h) p, hhmod]
          simp
        push_cast at h0
        have hrv : ((r.val : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
        rw [hrv] at h0
        have h2 : ((h : ℕ) : ZMod p) = -r := eq_neg_of_add_eq_zero_right h0
        show -(((h : ℕ) : ZMod p)) = r
        rw [h2]
        simp
      have hle := Fintype.card_le_of_surjective (fun h : ↥H => -(((h : ℕ) : ZMod p))) hsurj
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      rw [hcard, Fintype.card_coe] at hle
      omega
  let a : ℕ → ℕ := fun p => if h : p ∈ P then Classical.choose (hex p h) else 0
  have ha : ∀ p ∈ P, ∀ h ∈ H, (a p + h) % p ≠ 0 := by
    intro p hp h hh
    have hap : a p = Classical.choose (hex p hp) := by
      simp only [a, dif_pos hp]
    rw [hap]
    exact Classical.choose_spec (hex p hp) h hh
  have hnz : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne_zero
  have hpcop : Set.Pairwise (↑P : Set ℕ) (fun x y => Nat.Coprime x y) := by
    intro x hx y hy hxy
    exact (Nat.coprime_primes (hP x hx) (hP y hy)).mpr hxy
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id P hnz hpcop
  refine ⟨k, fun h hh => ?_⟩
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  rw [Nat.coprime_comm, (hP p hp).coprime_iff_not_dvd]
  intro hdvd
  have hmod : k ≡ a p [MOD p] := hk p hp
  have hmod2 : k + h ≡ a p + h [MOD p] := Nat.ModEq.add_right h hmod
  have hz : (k + h) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hz2 : (a p + h) % p = 0 := by
    have h' : (k + h) % p = (a p + h) % p := hmod2
    rw [← h']
    exact hz
  exact ha p hp h hh hz2
