import Conjectures.BenGreen.PyjamaDouble.Part013

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)















namespace OMA.Port25


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def digitFiber (p s ℓ lam : ℕ) (Y : Finset ℕ) : Finset ℕ :=
  (Y.filter (fun y => y % p ^ (s - ℓ) = lam)).image (· % p ^ s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_image_mod_le_card_image_mul {p : ℕ} {s ℓ L : ℕ}
    (Y : Finset ℕ) (hfib : ∀ lam, (digitFiber p s ℓ lam Y).card ≤ p ^ L) :
    (Y.image (· % p ^ s)).card ≤ p ^ L * (Y.image (· % p ^ (s - ℓ))).card := by
  have hdvd : p ^ (s - ℓ) ∣ p ^ s := pow_dvd_pow p (Nat.sub_le s ℓ)
  have himg : (Y.image (· % p ^ s)).image (· % p ^ (s - ℓ)) = Y.image (· % p ^ (s - ℓ)) := by
    rw [Finset.image_image]
    congr 1
    funext y
    exact Nat.mod_mod_of_dvd y hdvd
  rw [← himg]
  apply Finset.card_le_mul_card_image
  intro lam _
  calc ((Y.image (· % p ^ s)).filter (fun x => x % p ^ (s - ℓ) = lam)).card
      = (digitFiber p s ℓ lam Y).card := by
        congr 1
        ext x
        simp only [digitFiber, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hx⟩
          exact ⟨y, ⟨hy, by rwa [Nat.mod_mod_of_dvd y hdvd] at hx⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hyl⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by rwa [Nat.mod_mod_of_dvd y hdvd]⟩
    _ ≤ p ^ L := hfib lam


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem digit_pigeonhole {p : ℕ} (hp : 5 ≤ p) {n A L : ℕ} (hL : 0 < L)
    (hn : n = 8 * (A + 4 * L)) (Y : Finset ℕ) (hY : ∀ y ∈ Y, y < p ^ n)
    (hcard : p ^ n ≤ 4 * Y.card ^ 2) :
    ∃ s, A + 4 * L ≤ s ∧ s ≤ n ∧ ∃ lam : ℕ, p ^ L ≤ (digitFiber p s (4 * L) lam Y).card := by
  by_contra hcon
  push Not at hcon
  have hp0 : 0 < p := by omega
  set ℓ := 4 * L with hℓ
  have hℓpos : 0 < ℓ := by omega
  set J := (n - A) / ℓ with hJ
  have hJℓ : J * ℓ ≤ n - A := Nat.div_mul_le_self (n - A) ℓ
  have hJℓ' : n - A < J * ℓ + ℓ := by
    have := Nat.lt_div_mul_add (a := n - A) hℓpos; rw [hJ]; linarith
  have hAn : A ≤ n := by omega
  
  have htel : ∀ i, i ≤ J → Y.card ≤ (Y.image (· % p ^ (n - i * ℓ))).card * (p ^ L) ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [zero_mul, Nat.sub_zero, pow_zero, mul_one]
      apply le_of_eq
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      simp only at hab
      rwa [Nat.mod_eq_of_lt (hY a ha), Nat.mod_eq_of_lt (hY b hb)] at hab
    | succ i ih =>
      intro hi
      have hi' : i ≤ J := by omega
      have hs1 : A + ℓ ≤ n - i * ℓ := by
        have : (i + 1) * ℓ ≤ J * ℓ := Nat.mul_le_mul_right ℓ hi
        rw [add_mul, one_mul] at this
        omega
      have hstep := card_image_mod_le_card_image_mul (p := p) (s := n - i * ℓ) (ℓ := ℓ) (L := L)
        Y (fun lam => (hcon _ hs1 (by omega) lam).le)
      have heq : n - i * ℓ - ℓ = n - (i + 1) * ℓ := by rw [add_mul, one_mul]; omega
      rw [heq] at hstep
      calc Y.card ≤ (Y.image (· % p ^ (n - i * ℓ))).card * (p ^ L) ^ i := ih hi'
        _ ≤ (p ^ L * (Y.image (· % p ^ (n - (i + 1) * ℓ))).card) * (p ^ L) ^ i :=
            Nat.mul_le_mul_right _ hstep
        _ = (Y.image (· % p ^ (n - (i + 1) * ℓ))).card * (p ^ L) ^ (i + 1) := by ring
  have hlast := htel J le_rfl
  set sJ := n - J * ℓ with hsJ
  have hsJlt : sJ < A + ℓ := by omega
  have hcardJ : (Y.image (· % p ^ sJ)).card ≤ p ^ sJ := by
    calc (Y.image (· % p ^ sJ)).card ≤ (Finset.range (p ^ sJ)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
      _ = p ^ sJ := Finset.card_range _
  have hY2 : Y.card ≤ p ^ (sJ + L * J) := by
    calc Y.card ≤ (Y.image (· % p ^ sJ)).card * (p ^ L) ^ J := hlast
      _ ≤ p ^ sJ * (p ^ L) ^ J := Nat.mul_le_mul_right _ hcardJ
      _ = p ^ (sJ + L * J) := by rw [← pow_mul, ← pow_add]
  have hexp : 2 * (sJ + L * J) + 1 ≤ n := by
    have h4 : 4 * (L * J) = n - sJ := by
      have : J * ℓ = n - sJ := by omega
      rw [← this, hℓ]; ring
    omega
  have hlt : 4 * Y.card ^ 2 < p ^ n := by
    calc 4 * Y.card ^ 2 ≤ 4 * (p ^ (sJ + L * J)) ^ 2 := by
          apply Nat.mul_le_mul_left; exact Nat.pow_le_pow_left hY2 2
      _ = 4 * p ^ (2 * (sJ + L * J)) := by rw [← pow_mul, mul_comm (sJ + L * J) 2]
      _ < p * p ^ (2 * (sJ + L * J)) := by
          apply Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = p ^ (2 * (sJ + L * J) + 1) := by rw [pow_succ]; ring
      _ ≤ p ^ n := Nat.pow_le_pow_right hp0 hexp
  omega

end OMA.Port25
