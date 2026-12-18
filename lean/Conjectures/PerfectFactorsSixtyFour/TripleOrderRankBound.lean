import Mathlib

private def z2ToBool (x : ZMod 2) : Bool :=
  x != 0

private lemma z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> rfl

private lemma z2_eq_iff (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl
    exact z2_add_self x
  · intro h
    have h' := congrArg (· + y) h
    simpa [add_assoc, z2_add_self] using h'

private lemma z2_toBool_eq (x y : ZMod 2) : z2ToBool x = z2ToBool y ↔ x = y := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> simp [z2ToBool]

private lemma z2_ite_not (b : Bool) (z : ZMod 2) :
    (if !b then z else 0) + (if b then z else 0) = z := by
  cases b <;> simp

private lemma z2_ite_xor (b1 b2 : Bool) (z : ZMod 2) :
    (if b1 then z else 0) + (if b2 then z else 0) = if b1 ≠ b2 then z else 0 := by
  cases b1 <;> cases b2 <;> simp [z2_add_self]

private lemma z2_ite_add_tot (b : Bool) (z : ZMod 2) :
    (if b then z else 0) + z = if !b then z else 0 := by
  cases b <;> simp [z2_add_self]

private lemma rank_add_le (M N : Matrix (Fin 31) (Fin 31) (ZMod 2)) :
    (M + N).rank ≤ M.rank + N.rank := by
  have hle : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup
      (LinearMap.mem_range_self M.mulVecLin x)
      (LinearMap.mem_range_self N.mulVecLin x)
  have hmono : (M + N).rank ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin) :=
    Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  dsimp only [Matrix.rank] at hmono ⊢
  omega

private def pref (p : Equiv.Perm (Fin 31)) (d : Fin 31 → ZMod 2) (v : Fin 31) : ZMod 2 :=
  ∑ w : Fin 31, if p.symm w < p.symm v then d w else 0

private lemma pref_zero (p : Equiv.Perm (Fin 31)) (d : Fin 31 → ZMod 2) :
    pref p d (p 0) = 0 := by
  simp [pref]

private lemma pref_succ (p : Equiv.Perm (Fin 31)) (d : Fin 31 → ZMod 2) (k : Fin 30) :
    pref p d (p k.succ) = pref p d (p k.castSucc) + d (p k.castSucc) := by
  have hterm : ∀ w : Fin 31,
      (if p.symm w < k.succ then d w else 0) =
      (if p.symm w < k.castSucc then d w else 0) +
      (if w = p k.castSucc then d w else 0) := by
    intro w
    by_cases hw : w = p k.castSucc
    · subst hw
      simp
    · have hne : p.symm w ≠ k.castSucc := fun h =>
        hw (by simpa using congrArg p h)
      have hiff : p.symm w < k.succ ↔ p.symm w < k.castSucc := by
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        have hval : (p.symm w).val ≠ k.val := fun hv => hne (Fin.ext hv)
        omega
      simp [hw, hiff]
  simp only [pref, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_add_distrib]
  simp

private lemma pref_last (p : Equiv.Perm (Fin 31)) (d : Fin 31 → ZMod 2) :
    pref p d (p 30) + d (p 30) = ∑ w : Fin 31, d w := by
  have hterm : ∀ w : Fin 31,
      (if p.symm w < (30 : Fin 31) then d w else 0) +
      (if w = p 30 then d w else 0) = d w := by
    intro w
    by_cases hw : w = p 30
    · subst hw
      simp
    · have hne : p.symm w ≠ (30 : Fin 31) := fun h =>
        hw (by simpa using congrArg p h)
      have hlt : p.symm w < (30 : Fin 31) := by
        have hlt31 : (p.symm w).val < 31 := (p.symm w).isLt
        have hval : (p.symm w).val ≠ 30 := fun hv => hne (Fin.ext hv)
        exact Fin.lt_def.mpr (by omega)
      simp [hw, hlt]
  simp only [pref, Equiv.symm_apply_apply]
  rw [show d (p 30) = ∑ w : Fin 31, if w = p 30 then d w else 0 by simp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => hterm w)

private def recon (p : Equiv.Perm (Fin 31)) (s : Option (Fin 31) → Bool)
    (d : Fin 31 → ZMod 2) : Option (Fin 31) × Bool → ZMod 2
  | (none, b) => if b then ∑ w : Fin 31, d w else 0
  | (some v, b) =>
      (if s none then ∑ w : Fin 31, d w else 0) +
      pref p d v +
      (if !(s (some v)) then d v else 0) +
      (if b then d v else 0)

private lemma recon_in (p : Equiv.Perm (Fin 31)) (s : Option (Fin 31) → Bool)
    (d : Fin 31 → ZMod 2) (v : Fin 31) :
    recon p s d (some v, !(s (some v))) =
      (if s none then ∑ w : Fin 31, d w else 0) + pref p d v := by
  simp only [recon, add_assoc, z2_add_self, add_zero]

private lemma recon_out (p : Equiv.Perm (Fin 31)) (s : Option (Fin 31) → Bool)
    (d : Fin 31 → ZMod 2) (v : Fin 31) :
    recon p s d (some v, s (some v)) =
      (if s none then ∑ w : Fin 31, d w else 0) + pref p d v + d v := by
  simp only [recon, add_assoc, z2_ite_not]

private lemma recon_links (p : Equiv.Perm (Fin 31)) (s : Option (Fin 31) → Bool)
    (d : Fin 31 → ZMod 2) :
    let c : Option (Fin 31) × Bool → Bool := fun q => z2ToBool (recon p s d q)
    c (none, s none) = c (some (p 0), !(s (some (p 0)))) ∧
    (∀ k : Fin 30,
      c (some (p k.castSucc), s (some (p k.castSucc))) =
      c (some (p k.succ), !(s (some (p k.succ))))) ∧
    c (some (p 30), s (some (p 30))) = c (none, !(s none)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg z2ToBool
    rw [recon_in, pref_zero, add_zero]
    rfl
  · intro k
    apply congrArg z2ToBool
    rw [recon_out, recon_in, pref_succ, add_assoc]
  · apply congrArg z2ToBool
    rw [recon_out, add_assoc, pref_last, z2_ite_add_tot]
    rfl

private lemma pair_rank_bound
    (p1 p2 : Equiv.Perm (Fin 31))
    (s1 s2 : Option (Fin 31) → Bool)
    (Amat : Matrix (Fin 31) (Fin 31) (ZMod 2))
    (hAmat : ∀ v w : Fin 31,
      Amat v w = (if p1.symm w < p1.symm v then 1 else 0) +
        (if p2.symm w < p2.symm v then 1 else 0))
    (hconn : ∀ c : Option (Fin 31) × Bool → Bool,
      (c (none, s1 none) = c (some (p1 0), !(s1 (some (p1 0)))) ∧
       (∀ k : Fin 30,
         c (some (p1 k.castSucc), s1 (some (p1 k.castSucc))) =
         c (some (p1 k.succ), !(s1 (some (p1 k.succ))))) ∧
       c (some (p1 30), s1 (some (p1 30))) = c (none, !(s1 none))) →
      (c (none, s2 none) = c (some (p2 0), !(s2 (some (p2 0)))) ∧
       (∀ k : Fin 30,
         c (some (p2 k.castSucc), s2 (some (p2 k.castSucc))) =
         c (some (p2 k.succ), !(s2 (some (p2 k.succ))))) ∧
       c (some (p2 30), s2 (some (p2 30))) = c (none, !(s2 none))) →
      ∀ a b, c a = c b) :
    31 ≤ Amat.rank + ∑ u : Option (Fin 31), if s1 u ≠ s2 u then 1 else 0 := by
  let D : Matrix (Fin 31) (Fin 31) (ZMod 2) :=
    Matrix.diagonal (fun v => if s1 (some v) ≠ s2 (some v) then 1 else 0)
  let R : Matrix (Fin 31) (Fin 31) (ZMod 2) :=
    Matrix.of (fun _ _ => if s1 none ≠ s2 none then 1 else 0)
  let M : Matrix (Fin 31) (Fin 31) (ZMod 2) := Amat + D + R
  have hA : ∀ (d : Fin 31 → ZMod 2) (v : Fin 31),
      Amat.mulVec d v = pref p1 d v + pref p2 d v := by
    intro d v
    simp only [Matrix.mulVec, dotProduct, pref, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hAmat v w]
    by_cases h1 : p1.symm w < p1.symm v <;>
      by_cases h2 : p2.symm w < p2.symm v <;>
      simp [h1, h2, add_mul]
  have hD : ∀ (d : Fin 31 → ZMod 2) (v : Fin 31),
      D.mulVec d v = if s1 (some v) ≠ s2 (some v) then d v else 0 := by
    intro d v
    simp only [D, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hR : ∀ (d : Fin 31 → ZMod 2) (v : Fin 31),
      R.mulVec d v = if s1 none ≠ s2 none then ∑ w : Fin 31, d w else 0 := by
    intro d v
    simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply]
    split_ifs <;> simp
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro d hd
    have hMd : M.mulVec d = 0 := hd
    have hfeq : recon p1 s1 d = recon p2 s2 d := by
      funext ⟨u, b⟩
      cases u with
      | none => rfl
      | some v =>
        have hrow : M.mulVec d v = 0 := congrFun hMd v
        have hsum :
            (pref p1 d v + pref p2 d v) +
            (if s1 (some v) ≠ s2 (some v) then d v else 0) +
            (if s1 none ≠ s2 none then ∑ w : Fin 31, d w else 0) = 0 := by
          simpa [M, Matrix.add_mulVec, hA, hD, hR] using hrow
        have h1 := z2_ite_xor (s1 none) (s2 none) (∑ w : Fin 31, d w)
        have h2 :
            (if !(s1 (some v)) then d v else 0) + (if !(s2 (some v)) then d v else 0) =
            if s1 (some v) ≠ s2 (some v) then d v else 0 := by
          rw [z2_ite_xor]
          simp
        have h3 := z2_add_self (if b then d v else 0)
        have hdiff : recon p1 s1 d (some v, b) + recon p2 s2 d (some v, b) = 0 := by
          dsimp only [recon]
          calc ((if s1 none then ∑ w, d w else 0) + pref p1 d v +
                  (if !(s1 (some v)) then d v else 0) + (if b then d v else 0)) +
                ((if s2 none then ∑ w, d w else 0) + pref p2 d v +
                  (if !(s2 (some v)) then d v else 0) + (if b then d v else 0))
              = ((if s1 none then ∑ w, d w else 0) + (if s2 none then ∑ w, d w else 0)) +
                (pref p1 d v + pref p2 d v) +
                ((if !(s1 (some v)) then d v else 0) + (if !(s2 (some v)) then d v else 0)) +
                ((if b then d v else 0) + (if b then d v else 0)) := by abel
            _ = (if s1 none ≠ s2 none then ∑ w, d w else 0) +
                (pref p1 d v + pref p2 d v) +
                (if s1 (some v) ≠ s2 (some v) then d v else 0) + 0 := by
                  rw [h1, h2, h3]
            _ = (pref p1 d v + pref p2 d v) +
                (if s1 (some v) ≠ s2 (some v) then d v else 0) +
                (if s1 none ≠ s2 none then ∑ w, d w else 0) := by abel
            _ = 0 := hsum
        exact (z2_eq_iff _ _).mpr hdiff
    have hconst := hconn (fun q => z2ToBool (recon p1 s1 d q))
      (recon_links p1 s1 d) (by simpa [hfeq] using recon_links p2 s2 d)
    funext v
    have hv_bool : z2ToBool (recon p1 s1 d (some v, true)) =
        z2ToBool (recon p1 s1 d (some v, false)) :=
      hconst (some v, true) (some v, false)
    have hv : recon p1 s1 d (some v, true) = recon p1 s1 d (some v, false) :=
      (z2_toBool_eq _ _).mp hv_bool
    dsimp only [recon] at hv
    simpa using add_left_cancel hv
  have hM_rank : M.rank = 31 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    exact hrn
  have hD_rank : D.rank = ∑ v : Fin 31, if s1 (some v) ≠ s2 (some v) then 1 else 0 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : s1 (some v) ≠ s2 (some v) <;> simp [h]
  have hR_rank : R.rank ≤ if s1 none ≠ s2 none then 1 else 0 := by
    split_ifs with h
    · have hReq : R = Matrix.vecMulVec (fun _ : Fin 31 => (1 : ZMod 2)) (fun _ => 1) := by
        ext v w
        simp [R, Matrix.vecMulVec, h]
      rw [hReq]
      exact Matrix.rank_vecMulVec_le _ _
    · have hReq : R = 0 := by
        ext v w
        simp [R, h]
      rw [hReq, Matrix.rank_zero]
  have hle1 : M.rank ≤ Amat.rank + D.rank + R.rank :=
    (rank_add_le (Amat + D) R).trans (Nat.add_le_add_right (rank_add_le Amat D) _)
  have hopt : (∑ u : Option (Fin 31), if s1 u ≠ s2 u then 1 else 0) =
      (if s1 none ≠ s2 none then 1 else 0) +
      ∑ v : Fin 31, if s1 (some v) ≠ s2 (some v) then 1 else 0 :=
    Fintype.sum_option _
  omega

theorem Conjectures.PerfectFactorsSixtyFour.TripleOrderRankBound : (by
    classical
    exact
      ∀ (o : Fin 3 → Equiv.Perm (Fin 31)) (t : Fin 3 → Option (Fin 31) → Bool),
        let link := fun (i : Fin 3) (c : Option (Fin 31) × Bool → Bool)
            (u v : Option (Fin 31)) => c (u, t i u) = c (v, !(t i v))
        let inv := fun (i : Fin 3) (c : Option (Fin 31) × Bool → Bool) =>
          link i c none (some (o i 0)) ∧
          (∀ k : Fin 30, link i c (some (o i k.castSucc)) (some (o i k.succ))) ∧
          link i c (some (o i 30)) none
        let A : Fin 3 → Fin 3 → Matrix (Fin 31) (Fin 31) (ZMod 2) :=
          fun i j => Matrix.of (fun v w =>
            (if (o i).symm w < (o i).symm v then 1 else 0) +
            (if (o j).symm w < (o j).symm v then 1 else 0))
        (∀ i j : Fin 3, i ≠ j → ∀ c, inv i c → inv j c → ∀ a b, c a = c b) →
          29 ≤ (A 0 1).rank + (A 0 2).rank + (A 1 2).rank) := by
  classical
  intro o t link inv A hconn
  have hpair : ∀ i j : Fin 3, i ≠ j →
      31 ≤ (A i j).rank + ∑ u : Option (Fin 31), if t i u ≠ t j u then 1 else 0 := by
    intro i j hij
    refine pair_rank_bound (o i) (o j) (t i) (t j) (A i j) ?_ (hconn i j hij)
    intro v w
    by_cases h1 : (o i).symm w < (o i).symm v <;>
      by_cases h2 : (o j).symm w < (o j).symm v <;>
      simp [A, h1, h2]
  have h01 := hpair 0 1 (by simp)
  have h02 := hpair 0 2 (by simp)
  have h12 := hpair 1 2 (by simp)
  have hdist :
      (∑ u : Option (Fin 31), if t 0 u ≠ t 1 u then 1 else 0) +
      (∑ u : Option (Fin 31), if t 0 u ≠ t 2 u then 1 else 0) +
      (∑ u : Option (Fin 31), if t 1 u ≠ t 2 u then 1 else 0) ≤ 64 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ u : Option (Fin 31),
            ((if t 0 u ≠ t 1 u then 1 else 0) +
             (if t 0 u ≠ t 2 u then 1 else 0) +
             (if t 1 u ≠ t 2 u then 1 else 0))
        ≤ ∑ _u : Option (Fin 31), 2 := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            cases t 0 u <;> cases t 1 u <;> cases t 2 u <;> simp
      _ = 64 := by simp
  omega
