import Mathlib

namespace Ar19Aux

open scoped Classical

private def sgn (b : Bool) : ℤ := if b then -1 else 1

private lemma neg_one_pow_toNat (b : Bool) :
    (-1 : ℤ) ^ b.toNat = sgn b := by
  cases b <;> rfl

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> rfl

private def csf {m : ℕ} (f : Fin m → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i.val + k = j.val then f i * f j else 0

private def cs {m : ℕ} (x : Fin m → Bool) (k : ℕ) : ℤ :=
  csf (fun i => sgn (x i)) k

private def Cf (m : ℕ) (x : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i.val + k = j.val then (-1 : ℤ) ^ ((x i).toNat + (x j).toNat) else 0

private lemma Cf_eq_cs {m : ℕ} (x : Fin m → Bool) (k : ℕ) :
    Cf m x k = cs x k := by
  unfold Cf cs csf
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.val + k = j.val
  · simp only [if_pos h, pow_add, neg_one_pow_toNat, sgn]
  · simp [h]

private lemma csf_neg {m : ℕ} (f : Fin m → ℤ) (k : ℕ) :
    csf (fun i => -f i) k = csf f k := by
  unfold csf
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.val + k = j.val
  · simp only [if_pos h]
    ring
  · simp [h]

private lemma cs_not {m : ℕ} (x : Fin m → Bool) (k : ℕ) :
    cs (fun i => !(x i)) k = cs x k := by
  unfold cs
  have hfun : (fun i : Fin m => sgn (!(x i))) = (fun i => -sgn (x i)) := by
    funext i
    exact sgn_not (x i)
  rw [hfun, csf_neg]

private lemma rev_cond {m : ℕ} (a b : Fin m) (k : ℕ) :
    (m - (a.val + 1) + k = m - (b.val + 1)) ↔ (b.val + k = a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  omega

private lemma csf_rev {m : ℕ} (f : Fin m → ℤ) (k : ℕ) :
    csf (fun i => f (Fin.rev i)) k = csf f k := by
  unfold csf
  have houter :
      (∑ i : Fin m, ∑ j : Fin m,
        if i.val + k = j.val then f (Fin.rev i) * f (Fin.rev j) else 0)
      = ∑ a : Fin m, ∑ j : Fin m,
        if m - (a.val + 1) + k = j.val then f a * f (Fin.rev j) else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm
      (fun i : Fin m => ∑ j : Fin m,
        if i.val + k = j.val then f (Fin.rev i) * f (Fin.rev j) else 0)]
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [houter]
  have hinner :
      (∑ a : Fin m, ∑ j : Fin m,
        if m - (a.val + 1) + k = j.val then f a * f (Fin.rev j) else 0)
      = ∑ a : Fin m, ∑ b : Fin m,
        if m - (a.val + 1) + k = m - (b.val + 1) then f a * f b else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Equiv.sum_comp Fin.revPerm
      (fun j : Fin m =>
        if m - (a.val + 1) + k = j.val then f a * f (Fin.rev j) else 0)]
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [hinner]
  have hcond :
      (∑ a : Fin m, ∑ b : Fin m,
        if m - (a.val + 1) + k = m - (b.val + 1) then f a * f b else 0)
      = ∑ a : Fin m, ∑ b : Fin m,
        if b.val + k = a.val then f a * f b else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have hc := rev_cond a b k
    by_cases h : b.val + k = a.val
    · rw [if_pos (hc.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hc.mp hh)), if_neg h]
  rw [hcond]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.val + k = j.val
  · rw [if_pos h, if_pos h]
    ring
  · rw [if_neg h, if_neg h]

private lemma cs_rev {m : ℕ} (x : Fin m → Bool) (k : ℕ) :
    cs (fun i => x (Fin.rev i)) k = cs x k := by
  unfold cs
  exact csf_rev (fun i => sgn (x i)) k

private lemma csf_eq_lagcs {m : ℕ} (f : Fin m → ℤ) {k : ℕ} (hk : k < m) :
    csf f k = ∑ i : Fin m,
      if h : i.val + k < m then f i * f ⟨i.val + k, h⟩ else 0 := by
  unfold csf
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, if i.val + k = j.val then f i * f j else 0)
      = if h : i.val + k < m then f i * f ⟨i.val + k, h⟩ else 0 := by
    intro i
    by_cases h : i.val + k < m
    · rw [Finset.sum_eq_single (⟨i.val + k, h⟩ : Fin m)]
      · rw [if_pos rfl, dif_pos h]
      · intro j hj hne
        have hc : i.val + k ≠ j.val := by
          intro he
          exact hne (Fin.ext he.symm)
        simp [hc]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro j hj
      have hc : i.val + k ≠ j.val := by
        intro he
        apply h
        rw [he]
        exact j.isLt
      simp [hc]
  simp_rw [hinner]

private lemma sgn_y_eq {a b v : Bool} (h : (a != b) = v) :
    sgn b = sgn a * sgn v := by
  cases a <;> cases b <;> cases v <;> simp_all [sgn]

private lemma sgn_v_mul {a b : Bool} :
    sgn a * sgn b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> rfl

private lemma sgn_v_mul' {a b : Bool} :
    sgn a * sgn b = if a != b then -1 else 1 := by
  cases a <;> cases b <;> rfl

private lemma bne_rbne (a b : Bool) : ((a != b) != b) = a := by
  cases a <;> cases b <;> rfl

private lemma bne_self_right (a b : Bool) : ((a != b) != a) = b := by
  cases a <;> cases b <;> rfl

private lemma bne_false_eq (a : Bool) : (a != false) = a := by
  cases a <;> rfl

private lemma bne_true_eq (a : Bool) : (a != true) = !a := by
  cases a <;> rfl

private lemma sgn_cast_zmod2 (b : Bool) :
    ((sgn b : ℤ) : ZMod 2) = 1 := by
  cases b
  · rfl
  · decide

private lemma mismatch_cast (a b : Bool) (s t : ℤ)
    (hs : (s : ZMod 2) = 1) (ht : (t : ZMod 2) = 1) :
    (((if a != b then s * t else 0 : ℤ)) : ZMod 2) =
      (a.toNat : ZMod 2) + (b.toNat : ZMod 2) := by
  cases a <;> cases b <;> simp [hs, ht] <;> decide

private lemma bool_ne_sum_zmod2 {a b : Bool} (h : a ≠ b) :
    (a.toNat : ZMod 2) + (b.toNat : ZMod 2) = 1 := by
  cases a <;> cases b <;> simp_all

private lemma sum_lag_zmod2 {m r : ℕ} (hr : r < m) (v : Fin m → Bool)
    (hsmall : ∀ (t : ℕ) (ht : t < r),
      v ⟨t, by omega⟩ = v (Fin.rev ⟨t, by omega⟩))
    (hlast : v ⟨r, hr⟩ ≠ v (Fin.rev ⟨r, hr⟩)) :
    (∑ i : Fin m,
      if h : i.val + (m - 1 - r) < m then
        ((v i).toNat : ZMod 2) +
          ((v ⟨i.val + (m - 1 - r), h⟩).toNat : ZMod 2)
      else 0) = 1 := by
  let k := m - 1 - r
  change (∑ i : Fin m,
      if h : i.val + k < m then
        ((v i).toNat : ZMod 2) + ((v ⟨i.val + k, h⟩).toNat : ZMod 2)
      else 0) = 1
  let g : ℕ → ZMod 2 := fun x =>
    if h : x + k < m then
      ((v ⟨x, Nat.lt_of_le_of_lt (Nat.le_add_right x k) h⟩).toNat : ZMod 2) +
        ((v ⟨x + k, h⟩).toNat : ZMod 2)
    else 0
  have hstep1 :
      (∑ i : Fin m,
        if h : i.val + k < m then
          ((v i).toNat : ZMod 2) + ((v ⟨i.val + k, h⟩).toNat : ZMod 2)
        else 0)
      = ∑ i : Fin m, g i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.val + k < m
    · dsimp [g]
    · dsimp [g]
  rw [hstep1]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => g x) m]
  have hm_eq : m = (r + 1) + (m - (r + 1)) := by omega
  rw [show Finset.range m = Finset.range ((r + 1) + (m - (r + 1))) by
    exact congrArg Finset.range hm_eq]
  rw [Finset.sum_range_add]
  have hzero : (∑ x ∈ Finset.range (m - (r + 1)), g ((r + 1) + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    dsimp [g]
    have hnot : ¬ ((r + 1 + x) + k < m) := by
      dsimp [k]
      omega
    rw [dif_neg hnot]
  rw [hzero, add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun x : ℕ => g x) (r + 1)]
  let emb : Fin (r + 1) → Fin m := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hgterm : ∀ i : Fin (r + 1),
      g i.val = ((v (emb i)).toNat : ZMod 2) +
        ((v (Fin.rev (emb (Fin.rev i)))).toNat : ZMod 2) := by
    intro i
    have hlt : i.val + k < m := by
      have hi := i.isLt
      dsimp [k]
      omega
    dsimp [g]
    rw [dif_pos hlt]
    have hfirst : (⟨i.val,
        Nat.lt_of_le_of_lt (Nat.le_add_right i.val k) hlt⟩ : Fin m) = emb i := Fin.ext rfl
    have hsecond : (⟨i.val + k, hlt⟩ : Fin m) =
        Fin.rev (emb (Fin.rev i)) := by
      apply Fin.ext
      rw [Fin.val_rev, Fin.val_rev]
      simp [emb]
      dsimp [k]
      omega
    rw [hfirst, hsecond]
  simp_rw [hgterm]
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin (r + 1), ((v (Fin.rev (emb (Fin.rev i)))).toNat : ZMod 2)) =
        ∑ i : Fin (r + 1), ((v (Fin.rev (emb i))).toNat : ZMod 2) := by
    have h := Equiv.sum_comp (Fin.revPerm (n := r + 1))
      (fun i : Fin (r + 1) => ((v (Fin.rev (emb i))).toNat : ZMod 2))
    simpa [Fin.revPerm_apply] using h
  rw [hswap]
  rw [← Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc]
  have hcast :
      (∑ i : Fin r, (((v (emb i.castSucc)).toNat : ZMod 2) +
        ((v (Fin.rev (emb i.castSucc))).toNat : ZMod 2))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hsym := hsmall i.val i.isLt
    have h1 : emb i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [h1, hsym]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, htwo, zero_mul]
  rw [hcast, zero_add]
  have hlastEmb : emb (Fin.last r) = ⟨r, hr⟩ := Fin.ext rfl
  rw [hlastEmb]
  exact bool_ne_sum_zmod2 hlast

private lemma diff_eq_two_sum {m : ℕ} (x y v : Fin m → Bool)
    (hv : ∀ i, (x i != y i) = v i) {k : ℕ} (hk : k < m) :
    csf (fun i => sgn (x i)) k - csf (fun i => sgn (y i)) k
      = 2 * ∑ i : Fin m,
          if h : i.val + k < m then
            (if v i != v ⟨i.val + k, h⟩ then
              sgn (x i) * sgn (x ⟨i.val + k, h⟩) else 0)
          else 0 := by
  rw [csf_eq_lagcs (fun i => sgn (x i)) hk,
      csf_eq_lagcs (fun i => sgn (y i)) hk]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val + k < m
  · simp only [dif_pos h]
    let j : Fin m := ⟨i.val + k, h⟩
    have hgi : sgn (y i) = sgn (x i) * sgn (v i) := sgn_y_eq (hv i)
    have hgj : sgn (y j) = sgn (x j) * sgn (v j) := sgn_y_eq (hv j)
    dsimp [j] at hgj
    rw [hgi, hgj]
    have hprod : sgn (v i) * sgn (v ⟨i.val + k, h⟩) =
        if v i != v ⟨i.val + k, h⟩ then -1 else 1 := sgn_v_mul'
    have hrewrite :
        sgn (x i) * sgn (x ⟨i.val + k, h⟩) -
          (sgn (x i) * sgn (v i)) *
            (sgn (x ⟨i.val + k, h⟩) * sgn (v ⟨i.val + k, h⟩))
        = sgn (x i) * sgn (x ⟨i.val + k, h⟩) *
            (1 - sgn (v i) * sgn (v ⟨i.val + k, h⟩)) := by ring
    rw [hrewrite, hprod]
    cases v i <;> cases v ⟨i.val + k, h⟩ <;> simp <;> ring
  · simp only [dif_neg h]
    ring

private lemma necessity_step {m r : ℕ} (x y v : Fin m → Bool)
    (hxy : ∀ i, (x i != y i) = v i)
    (hcs : ∀ k, cs x k = cs y k)
    (hr : r < m)
    (hsmall : ∀ t (ht : t < m), t < r →
      v ⟨t, ht⟩ = v (Fin.rev ⟨t, ht⟩))
    (hlast : v ⟨r, hr⟩ ≠ v (Fin.rev ⟨r, hr⟩)) : False := by
  let k := m - 1 - r
  have hk : k < m := by dsimp [k]; omega
  let S : ℤ := ∑ i : Fin m,
    if h : i.val + k < m then
      (if v i != v ⟨i.val + k, h⟩ then
        sgn (x i) * sgn (x ⟨i.val + k, h⟩) else 0)
    else 0
  have hdiff0 : cs x k - cs y k = 2 * S :=
    diff_eq_two_sum x y v hxy hk
  have hcs0 : cs x k - cs y k = 0 := by
    rw [hcs k, sub_self]
  have hS : S = 0 := by
    have h2 : 2 * S = 0 := by
      rw [← hdiff0]
      exact hcs0
    omega
  have hcast_diff : ((S : ℤ) : ZMod 2) = 0 := by
    rw [hS]
    simp
  have hcast_sum : ((S : ℤ) : ZMod 2) =
      (∑ i : Fin m,
        if h : i.val + k < m then
          ((v i).toNat : ZMod 2) +
            ((v ⟨i.val + k, h⟩).toNat : ZMod 2)
        else 0) := by
    dsimp only [S]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.val + k < m
    · rw [dif_pos h, dif_pos h]
      exact mismatch_cast (v i) (v ⟨i.val + k, h⟩)
        (sgn (x i)) (sgn (x ⟨i.val + k, h⟩))
        (sgn_cast_zmod2 _) (sgn_cast_zmod2 _)
    · rw [dif_neg h, dif_neg h]
      simp
  have hsum := sum_lag_zmod2 (m := m) (r := r) hr v
    (fun t ht => hsmall t (by omega) ht) hlast
  have hone : (0 : ZMod 2) = 1 := by
    rw [← hcast_diff, hcast_sum, hsum]
  exact absurd hone (by decide)

end Ar19Aux

open Ar19Aux

theorem Conjectures.TriangleLogSaving.Ar19 : (open scoped Classical in
∀ m : ℕ, ∀ v : Fin m → Bool,
 let C := fun (x : Fin m → Bool) (k : ℕ) =>
  ∑ i : Fin m, ∑ j : Fin m, if i.val+k=j.val then (-1:ℤ)^((x i).toNat+(x j).toNat) else 0
 (∃ x y : Fin m → Bool, (∀ i, (x i != y i) = v i) ∧ (∀ k, C x k = C y k)) ↔
 ∀ i, v i = v (Fin.rev i)) := by
  intro m v
  change (∃ x y : Fin m → Bool,
      (∀ i, (x i != y i) = v i) ∧ (∀ k, Cf m x k = Cf m y k)) ↔
    ∀ i, v i = v (Fin.rev i)
  constructor
  · intro h
    rcases h with ⟨x, y, hxy, hC⟩
    have hcs : ∀ k, cs x k = cs y k := by
      intro k
      calc cs x k = Cf m x k := (Cf_eq_cs x k).symm
        _ = Cf m y k := hC k
        _ = cs y k := Cf_eq_cs y k
    intro i
    suffices hmain : ∀ r (hr : r < m),
        v ⟨r, hr⟩ = v (Fin.rev ⟨r, hr⟩) from hmain i.val i.isLt
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      by_cases hlt : r < (Fin.rev ⟨r, hr⟩).val
      · by_contra hne
        exact necessity_step x y v hxy hcs hr
          (fun t ht htr => ih t htr ht)
          hne
      · by_cases hgt : r > (Fin.rev ⟨r, hr⟩).val
        · have hrev_lt : (Fin.rev ⟨r, hr⟩).val < r := hgt
          have hrev_lt_m : (Fin.rev ⟨r, hr⟩).val < m :=
            (Fin.rev ⟨r, hr⟩).isLt
          have hrev := ih (Fin.rev ⟨r, hr⟩).val hrev_lt hrev_lt_m
          have e1 : (⟨(Fin.rev ⟨r, hr⟩).val, hrev_lt_m⟩ : Fin m) =
              Fin.rev ⟨r, hr⟩ := Fin.ext rfl
          calc v ⟨r, hr⟩ = v (Fin.rev (Fin.rev ⟨r, hr⟩)) := by
                rw [Fin.rev_rev]
            _ = v (Fin.rev ⟨(Fin.rev ⟨r, hr⟩).val, hrev_lt_m⟩) := by
                rw [e1]
            _ = v ⟨(Fin.rev ⟨r, hr⟩).val, hrev_lt_m⟩ := hrev.symm
            _ = v (Fin.rev ⟨r, hr⟩) := by rw [e1]
        · have heq : r = (Fin.rev ⟨r, hr⟩).val := by omega
          have hfin : (⟨r, hr⟩ : Fin m) = Fin.rev ⟨r, hr⟩ :=
            Fin.ext heq
          exact congrArg v hfin
  · intro hv
    let h : ℕ := m / 2
    let b : Bool :=
      if hm : h < m then (if m % 2 = 1 then v ⟨h, hm⟩ else false) else false
    let x : Fin m → Bool := fun i =>
      if 2 * i.val < m then false else (v i != b)
    let y : Fin m → Bool := fun i => x i != v i
    have hxy : ∀ i, (x i != y i) = v i := by
      intro i
      dsimp [y]
      cases x i <;> cases v i <;> rfl
    have hy : ∀ i, y i = (x (Fin.rev i) != b) := by
      intro i
      by_cases hlt : 2 * i.val < m
      · have hx : x i = false := by simp [x, hlt]
        have hyi : y i = v i := by simp [y, hx]
        rw [hyi]
        by_cases hctr : i.val = (Fin.rev i).val
        · rw [Fin.val_rev] at hctr
          have hm_eq : m = 2 * i.val + 1 := by
            have hi := i.isLt
            omega
          have hm_lt : h < m := by dsimp [h]; omega
          have hmod : m % 2 = 1 := by omega
          have hhalf : h = i.val := by dsimp [h]; omega
          have hb : b = v i := by
            dsimp [b]
            rw [dif_pos hm_lt, if_pos hmod]
            congr 1
            exact Fin.ext hhalf
          have hlt' : 2 * (m - (i.val + 1)) < m := by
            omega
          have hxrev : x (Fin.rev i) = false := by
            dsimp [x]
            rw [if_pos hlt']
          rw [hxrev, hb]
          cases v i <;> rfl
        · rw [Fin.val_rev] at hctr
          have hge : ¬ 2 * (m - (i.val + 1)) < m := by
            have hi := i.isLt
            omega
          have hxrev : x (Fin.rev i) = (v (Fin.rev i) != b) := by
            dsimp [x]
            rw [if_neg hge]
          rw [hxrev, hv i, bne_rbne]
      · have hx : x i = (v i != b) := by
          dsimp [x]
          rw [if_neg hlt]
        have hyi : y i = b := by
          dsimp [y]
          rw [hx]
          exact bne_self_right (v i) b
        have hlt' : 2 * (m - (i.val + 1)) < m := by
          have hi := i.isLt
          omega
        have hxrev : x (Fin.rev i) = false := by
          dsimp [x]
          rw [if_pos hlt']
        rw [hyi, hxrev]
        cases b <;> rfl
    refine ⟨x, y, hxy, ?_⟩
    intro k
    rw [Cf_eq_cs, Cf_eq_cs]
    by_cases hbF : b = false
    · have hy' : y = fun i => x (Fin.rev i) := by
        funext i
        have hi := hy i
        rw [hbF] at hi
        rw [hi, bne_false_eq]
      rw [hy']
      exact (cs_rev x k).symm
    · have hbT : b = true := by
        cases h : b with
        | false => exact False.elim (hbF h)
        | true => rfl
      have hy' : y = fun i => !(x (Fin.rev i)) := by
        funext i
        have hi := hy i
        rw [hbT] at hi
        rw [hi, bne_true_eq]
      rw [hy', cs_not]
      exact (cs_rev x k).symm
