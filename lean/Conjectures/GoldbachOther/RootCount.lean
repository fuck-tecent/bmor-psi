import Mathlib

theorem Conjectures.GoldbachOther.RootCount : (by
  classical
  exact ∀ n q : ℕ, Nat.Prime q → Odd q →
    let ρ : ℕ → ℕ := fun q => ((Finset.range q).filter (fun a => Nat.ModEq q n (2 * a ^ 2))).card
    ρ q = if q ∣ n then 1 else if IsSquare ((2 : ZMod q) * (n : ZMod q)) then 2 else 0) := by
  classical
  intro n q hq oddq ρ
  dsimp only [ρ]
  let _ : Fact q.Prime := ⟨hq⟩
  have q3 : 2 < q := by
    have := hq.two_le
    obtain ⟨k,hk⟩ := oddq
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun d => q3.not_ge (Nat.le_of_dvd (by decide : (0:ℕ)<2) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  let y : ZMod q := 2 * (n : ZMod q)
  let roots := Finset.univ.filter (fun z : ZMod q => y = z^2)
  have test (a : ℕ) : Nat.ModEq q n (2*a^2) ↔ y = ((2 : ZMod q) * a)^2 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    unfold y
    rw [mul_pow,show (2:ZMod q)^2 * (a:ZMod q)^2 = 2*(2*(a:ZMod q)^2) by ring]
    exact (mul_right_inj' h2).symm
  have count : ((Finset.range q).filter (fun a => Nat.ModEq q n (2*a^2))).card = roots.card := by
    refine Finset.card_bij (fun a _ => (2 : ZMod q) * a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(test a).mp (Finset.mem_filter.mp ha).2⟩
    · intro a ha b hb h
      have e := (mul_right_inj' h2).mp h
      have eq := (ZMod.natCast_eq_natCast_iff a b q).mp e
      exact eq.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
    · intro z hz
      let w := z / (2 : ZMod q)
      have e : (2 : ZMod q) * w.val = z := by
        rw [ZMod.natCast_zmod_val]
        exact mul_div_cancel₀ z h2
      refine ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.val_lt, (test _).mpr ?_⟩, e⟩
      rw [e]
      exact (Finset.mem_filter.mp hz).2
  rw [count]
  split
  next hn =>
    have yz : y = 0 := by rw [show y = 2*(n:ZMod q) from rfl,(ZMod.natCast_eq_zero_iff n q).mpr hn,mul_zero]
    have eq : roots = {0} := by
      ext z
      simp [roots,yz,eq_comm]
    simp [eq]
  rename_i hn
  have ny : y ≠ 0 := mul_ne_zero h2 (mt (ZMod.natCast_eq_zero_iff n q).mp hn)
  split
  next sq =>
    change IsSquare y at sq
    obtain ⟨z,hz⟩ := sq
    have nz : z ≠ 0 := by intro e;rw [e,mul_zero] at hz;exact ny hz
    have ne : z ≠ -z := by
      intro e
      exact mul_ne_zero h2 nz (by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr e)
    have eq : roots = {z,-z} := by
      ext w
      simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      rw [hz,←pow_two,eq_comm,sq_eq_sq_iff_eq_or_eq_neg]
    rw [eq,Finset.card_pair ne]
  rename_i sq
  change ¬IsSquare y at sq
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem fun z hz =>
    sq ⟨z,by rw [←pow_two];exact (Finset.mem_filter.mp hz).2⟩
