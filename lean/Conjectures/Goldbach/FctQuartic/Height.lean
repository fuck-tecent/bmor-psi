import Conjectures.Goldbach.FctQuartic.Finite
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

noncomputable section
namespace Quartic
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {X Y : ℤ} {A J C n : ℕ} {r u : ℝ}

lemma arch_bound (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = C) {a b x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y)
    (ha : a^2=y+x) (hb : b^2=y-x) :
    log (‖a‖ ^ ((2:ℝ)/square.n) + ‖b‖ ^ ((2:ℝ)/square.n)) ≤ log 2 + logHt A J C / 4 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow,hx,← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow,hy,← hY]; simp
  have hp : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]; simp
  have hpos : 0 < ‖a‖ := by
    have he : 0 < ‖y+x‖ := pos_of_mul_pos_left (by rw [hp]; exact_mod_cast h.c_pos) (norm_nonneg _)
    rw [←ha,norm_pow] at he
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h0; rw [← h0] at he; norm_num at he)
  have hh : ((‖a‖^2+‖b‖^2)/2)^2 = (max A (max J C) : ℕ) := by
    rw [← norm_pow,← norm_pow,ha,hb]
    have he : (A:ℝ)+J+C = 2*(max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A+J+C = 2*max A (max J C))
    have hl := parallelogram_law_with_norm ℂ y x
    rw [hpx,hpy] at hl
    linear_combination hl/4 + hp/2 + he/2
  rw [show (square.n:ℝ)=2 by norm_num [Shape.n],div_self (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_one,Real.rpow_one,logHt,←hh,log_pow]
  have hbnd : log ((‖a‖+‖b‖)^2) ≤ log (2^2*((‖a‖^2+‖b‖^2)/2)) :=
    log_le_log (by positivity) (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hbnd
  push_cast at *
  linarith

lemma enlarge (ω : Qbar) (S : Finset Qbar) (hc : S.card=2)
    (hs : inverseStable ω S) (he : ∀ t ∈ S, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ∃ R : Finset Qbar, R.card ≤ 4 ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ t, t^2 ∈ S → t ∈ R := by
  classical
  let R := S.biUnion fun t => Polynomial.nthRootsFinset 2 t
  have mem (t : Qbar) : t ∈ R ↔ t^2 ∈ S := by
    simp [R,Polynomial.mem_nthRootsFinset (by decide : 0 < 2)]
  refine ⟨R,?_,?_,?_,fun t => (mem t).mpr⟩
  · have h : R.card ≤ S.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    omega
  · intro t ht σ
    simp only [mem,inv_pow,← map_pow]
    exact hs _ ((mem _).mp ht) σ
  · intro t ht
    have h := he _ ((mem _).mp ht)
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp at h

def sign {K : Type*} [Neg K] (a : K) (i : Bool) := if i then a else -a

theorem log_bound (h : Conditions n r u A J C) :
    r*log A ≤ max (logHt A J C / 4) 9 + log 2 + 2.020 + u*log 2 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := signed h.sum
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y+x) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y-x) (by decide : 0 < 2)
  obtain ⟨ω,hω⟩ := square.exists_root Qbar
  obtain ⟨S,card,mem,stable,avoid⟩ := envelope ω hx hy
    (by have := h.sum.a_pos; omega) (by have := h.sum.b_pos; omega)
    (by have := h.sum.c_pos; omega)
  obtain ⟨R,cr,sr,ar,mr⟩ := enlarge ω S card stable avoid
  have inside (i : Bool) : sign a i / b ∈ R := by
    apply mr
    rw [div_pow,hb,show (sign a i)^2=a^2 by cases i <;> simp [sign],ha]
    exact mem
  let L := max (logHt A J C / 4) 9
  have hs := ((HasPrimeSum.factorization A).const_mul r).sub (HasPrimeSum.two.const_mul (1+u))
  have hc := HasPrimeSum.two.div_const 2
  have hg := global_of_spectral @Spectral.inequality localBridge
  have hi : primeSum (fun p => r*(A.factorization p.val:ℝ)-(1+u)*w p) ≤
      log 2 + L + square.delta + max 0 (log ((square.n:ℝ)*R.card/2)+budget (21/8)) := by
    refine hg square ω R (sign a) (fun _ => b) (21/8) _ _ (fun p => w p/2)
      hω sr ar inside (by norm_num) hs.fin hc.fin ?_ ?_ ?_
    · intro i σ
      have he := arch_bound h.sum hX hY hd (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
        (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
      have eq : ‖σ (sign a i)‖ = ‖σ a‖ := by cases i <;> simp [sign]
      rw [eq]
      exact he.trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      obtain ⟨f,g,hf,hg',hcap,ht⟩ := localPair (p:=p) h hX hY hd
        (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
        (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
      have neg : square.padMin (-(σ a)) (σ b) = square.padMin (σ a) (σ b) := by
        simp [padMin,padVal]
      refine ⟨fun i => if i then f else g,?_,?_⟩
      · intro i
        cases i
        · simpa [sign,neg_div,neg] using And.intro hg' hcap
        · exact ⟨hf,hcap⟩
      · simp only [Fintype.sum_bool,Fintype.card_bool,sign,ite_true,Bool.false_eq_true,
          ite_false,map_neg,neg,Nat.cast_ofNat]
        linarith
    · change 9 + primeSum (fun p : Nat.Primes => (if p.val=2 then 1 else 0)/2) ≤ log 2 + L
      rw [hc.eq]
      have : 9 ≤ L := le_max_right ..
      linarith [log_two_gt_d9]
  unfold w at hi
  rw [hs.eq] at hi
  have he := Fiber.expense_four
  rw [Fiber.expense,Fiber.d_four,Fiber.q,Fiber.totalLoss, Nat.cast_one, mul_one] at he
  change square.delta + max 0 (log 4 + budget (21/8)) + log 2 ≤ 2.020 at he
  have hle : log ((square.n:ℝ)*R.card/2) ≤ log 4 := by
    have hp : 0 < R.card := Finset.card_pos.mpr ⟨_,inside true⟩
    apply log_le_log (by rw [show (square.n:ℝ) = 2 by norm_num [Shape.n]]; positivity)
    rw [show (square.n:ℝ) = 2 by norm_num [Shape.n]]
    linarith [show (R.card:ℝ) ≤ 4 by exact_mod_cast cr]
  have hbnd := max_le_max (le_refl (0:ℝ)) (add_le_add hle (le_refl (budget (21/8))))
  change _ ≤ L + _ + _ + _
  linarith

end Quartic
