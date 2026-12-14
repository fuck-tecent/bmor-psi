import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Three

/-! For degrees six and eight we list a pair, and a backup pair
avoiding each possible excluded member. Irreducibility of the lifts
is certified by the degree-bounded Bezout tests from Tiny. -/

namespace CapelliSplit.Low
open Polynomial PosSplit PosSplit.Tiny PosSplit.Slab PosSplit.BitPoly

structure SmallTable where
  ws : List (ℕ × ℕ)
  data : ℕ

def block (data m j : ℕ) := (data >>> (8*(m*6+j))) % 256

def okSmall (n m : ℕ) (ws : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  check n (code n m u) && ws.any (fun p => p.1 == u)

def okPair (n m : ℕ) (w : SmallTable) (i : ℕ) : Bool :=
  let x := block w.data m i
  let y := block w.data m (i+1)
  okSmall n m w.ws x && okSmall n m w.ws y && apart n m x y

def backup (n m : ℕ) (w : SmallTable) (i j : ℕ) : Bool :=
  okPair n m w i &&
    block w.data m i != block w.data m j &&
    block w.data m (i+1) != block w.data m j

def allSmall (n a b : ℕ) (w : SmallTable) : Bool :=
  (w.ws.all fun p => checkLift n a b p.1 p.2) &&
    ((List.range (2^(n-1))).all fun m =>
      okPair n m w 0 && backup n m w 2 0 && backup n m w 4 1)

variable {n a b m : ℕ} {f : ℤ[X]} {w : SmallTable}

theorem finiteSound (hn : 2 ≤ n) (hu : n < 128) (hf : Good f n)
    (hs : ∃ k ≤ n, f.coeff k ≤ 6) (he : Ends f n a b)
    (hw : allSmall n a b w = true) : Solved f n := by
  obtain ⟨m,hl,hm⟩ := exists_fits f n
  apply ofDuo hn hu hf hs he hm
  unfold allSmall at hw
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at hw
  let B := block w.data m
  have hch (u : ℕ) (h : okSmall n m w.ws u = true) : Choice n a b m u := by
    rw [okSmall,Bool.and_eq_true,List.any_eq_true] at h
    obtain ⟨hc,p,hp,heq⟩ := h
    have h := hw.1 p hp
    rw [beq_iff_eq] at heq
    rw [heq] at h
    exact ⟨check_sound hc,irreducible_of_checkLift (by omega) he h⟩
  have hp (i e : ℕ) (h : okPair n m w i = true)
      (h₁ : code n m (B i) ≠ e) (h₂ : code n m (B (i+1)) ≠ e) : Duo n a b m e := by
    simp only [okPair,Bool.and_eq_true,apart,Bool.not_eq_true'] at h
    exact ⟨_,_,hch _ h.1.1,hch _ h.1.2,h₁,h₂,h.2⟩
  have hb (i j : ℕ) (h : backup n m w i j = true) : Duo n a b m (code n m (B j)) := by
    simp only [backup,Bool.and_eq_true,bne_iff_ne] at h
    exact hp i _ h.1.1 (code_ne h.1.2) (code_ne h.2)
  have h := hw.2 m (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true] at h
  intro e
  by_cases hx : code n m (B 0) = e
  · subst e; exact hb _ _ h.1.2
  by_cases hy : code n m (B 1) = e
  · subst e; exact hb _ _ h.2
  exact hp 0 _ h.1.1 hx hy

end CapelliSplit.Low
