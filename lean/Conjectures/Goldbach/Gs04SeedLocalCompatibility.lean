import Mathlib

private def Seeds (n m d e : ℕ) : Prop :=
  ∃ a b : ℕ, a < m ∧ b < m ∧ Nat.ModEq m (a+b) n ∧
    a.Coprime m ∧ b.Coprime m ∧ Nat.ModEq d (a^2) 1 ∧ Nat.ModEq e (b^2) 1

private theorem combineSeeds {n m k d e f g : ℕ}
    (c : m.Coprime k) (cd : d.Coprime f) (ce : e.Coprime g)
    (hd : d ∣ m) (he : e ∣ m) (hf : f ∣ k) (hg : g ∣ k)
    (u : Seeds n m d e) (v : Seeds n k f g) :
    Seeds n (m*k) (d*f) (e*g) := by
  obtain ⟨a,b,ha,_,s,ca,cb,qa,qb⟩ := u
  obtain ⟨x,y,hx,_,t,cx,cy,qx,qy⟩ := v
  have hm := Nat.ne_of_gt (Nat.zero_le a |>.trans_lt ha)
  have hk := Nat.ne_of_gt (Nat.zero_le x |>.trans_lt hx)
  let A := Nat.chineseRemainder c a x
  let B := Nat.chineseRemainder c b y
  obtain ⟨am,ak⟩ := A.property
  obtain ⟨bm,bk⟩ := B.property
  exact ⟨A.val,B.val,Nat.chineseRemainder_lt_mul c a x hm hk,
    Nat.chineseRemainder_lt_mul c b y hm hk,
    (Nat.modEq_and_modEq_iff_modEq_mul c).mp
      ⟨(am.add bm).trans s,(ak.add bk).trans t⟩,
    Nat.coprime_mul_iff_right.mpr ⟨am.gcd_eq.trans ca,ak.gcd_eq.trans cx⟩,
    Nat.coprime_mul_iff_right.mpr ⟨bm.gcd_eq.trans cb,bk.gcd_eq.trans cy⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul cd).mp
      ⟨((am.of_dvd hd).pow 2).trans qa,((ak.of_dvd hf).pow 2).trans qx⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul ce).mp
      ⟨((bm.of_dvd he).pow 2).trans qb,((bk.of_dvd hg).pow 2).trans qy⟩⟩

private theorem seedDvd {x d : ℕ} (h : Nat.ModEq d x 1) : d ∣ x-1 := by
  by_cases hx : 1 ≤ x
  · exact (Nat.modEq_iff_dvd' hx).mp h.symm
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact dvd_zero _

private theorem seed3 (n : ℕ) : Seeds n 3 1 1 := by
  have h : ∀ r : Fin 3, ∃ a b : Fin 3, Nat.ModEq 3 (a.val+b.val) r.val ∧
      a.val.Coprime 3 ∧ b.val.Coprime 3 ∧ Nat.ModEq 1 (a.val^2) 1 ∧
      Nat.ModEq 1 (b.val^2) 1 := by decide
  obtain ⟨a,b,s,u⟩ := h ⟨n % 3, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,a.isLt,b.isLt,s.trans (Nat.mod_modEq n 3),u⟩

private theorem seed5 (n : ℕ) : Seeds n 5 5 1 := by
  have h : ∀ r : Fin 5, ∃ a b : Fin 5, Nat.ModEq 5 (a.val+b.val) r.val ∧
      a.val.Coprime 5 ∧ b.val.Coprime 5 ∧ Nat.ModEq 5 (a.val^2) 1 ∧
      Nat.ModEq 1 (b.val^2) 1 := by decide
  obtain ⟨a,b,s,u⟩ := h ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,a.isLt,b.isLt,s.trans (Nat.mod_modEq n 5),u⟩

private theorem seed7 (n : ℕ) : Seeds n 7 7 1 := by
  have h : ∀ r : Fin 7, ∃ a b : Fin 7, Nat.ModEq 7 (a.val+b.val) r.val ∧
      a.val.Coprime 7 ∧ b.val.Coprime 7 ∧ Nat.ModEq 7 (a.val^2) 1 ∧
      Nat.ModEq 1 (b.val^2) 1 := by decide
  obtain ⟨a,b,s,u⟩ := h ⟨n % 7, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,a.isLt,b.isLt,s.trans (Nat.mod_modEq n 7),u⟩

private theorem seed11 (n : ℕ) : Seeds n 11 1 11 := by
  have h : ∀ r : Fin 11, ∃ a b : Fin 11, Nat.ModEq 11 (a.val+b.val) r.val ∧
      a.val.Coprime 11 ∧ b.val.Coprime 11 ∧ Nat.ModEq 1 (a.val^2) 1 ∧
      Nat.ModEq 11 (b.val^2) 1 := by decide
  obtain ⟨a,b,s,u⟩ := h ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,a.isLt,b.isLt,s.trans (Nat.mod_modEq n 11),u⟩

private theorem seed13 (n : ℕ) : Seeds n 13 1 13 := by
  have h : ∀ r : Fin 13, ∃ a b : Fin 13, Nat.ModEq 13 (a.val+b.val) r.val ∧
      a.val.Coprime 13 ∧ b.val.Coprime 13 ∧ Nat.ModEq 1 (a.val^2) 1 ∧
      Nat.ModEq 13 (b.val^2) 1 := by decide
  obtain ⟨a,b,s,u⟩ := h ⟨n % 13, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,a.isLt,b.isLt,s.trans (Nat.mod_modEq n 13),u⟩

theorem Conjectures.Goldbach.Gs04SeedLocalCompatibility : (by
  classical
  exact
    ∀ n : ℕ, Even n → ∃ a b : ℕ, a<30030 ∧ b<30030 ∧ (a+b) % 30030=n % 30030 ∧
      Nat.Coprime a 30030 ∧ Nat.Coprime b 30030 ∧
      35 ∣ a^2-1 ∧ 143 ∣ b^2-1) := by
  intro n hn
  have h2 : Seeds n 2 1 1 :=
    ⟨1,1,by decide,by decide, (show Nat.ModEq 2 (1+1) 0 by decide).trans
      (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hn)).symm,
      by decide,by decide,by decide,by decide⟩
  have h6 : Seeds n 6 1 1 := combineSeeds (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h2 (seed3 n)
  have h35 : Seeds n 35 35 1 := combineSeeds (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed5 n) (seed7 n)
  have h143 : Seeds n 143 1 143 := combineSeeds (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed11 n) (seed13 n)
  have h210 : Seeds n 210 35 1 := combineSeeds (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h6 h35
  have h : Seeds n 30030 35 143 := combineSeeds (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h210 h143
  obtain ⟨a,b,ha,hb,s,u,v,q,r⟩ := h
  exact ⟨a,b,ha,hb,s,u,v,seedDvd q,seedDvd r⟩
