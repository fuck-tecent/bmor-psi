import Conjectures.Goldbach.PcSphericalMeanSquare.PrimeCap
import Conjectures.Goldbach.PcSphericalMeanSquare.Product2

namespace SphMS.SpherePC
noncomputable section
open Real Finset Filter PCDist Pc4

variable {h b : ℕ} {t : Fin h → Finset ℕ}

def stop (h : ℕ) := h - h/200000

def Cell (b : ℕ) (t : Fin h → Finset ℕ) :=
  ∀ i, (∃ l u, t i = Icc l u ∧ u < b) ∧ 0 < (t i).card ∧
    (i.val < stop h → Allowed b (t i).card ∧ 24*b ≤ 25*(t i).card)

theorem Cell.lt (ht : Cell b t) {x} (hx : x ∈ grid t) (i : Fin h) : x i < b := by
  obtain ⟨l,u,e,hu⟩ := (ht i).1
  have hi := mem.mp hx i
  rw [e,mem_Icc] at hi
  exact hi.2.trans_lt hu

theorem length_improved {m : ℕ} (hb : 100 ≤ b) (hm : 24*b ≤ 25*m) :
    (b:ℝ)^(100/101:ℝ) ≤ (m:ℝ) := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (24:ℝ) * b ≤ 25*m := by exact_mod_cast hm
  refine le_trans ?_ (show (24:ℝ)/25 * b ≤ m by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (101:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (100/101:ℝ)*↑(101:ℕ) = ↑(100:ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have ha : (1:ℝ) ≤ (24/25:ℝ)^101 * b :=
    (show (1:ℝ) ≤ (24/25:ℝ)^101 * 100 by norm_num).trans
      (mul_le_mul_of_nonneg_left hb' (by positivity))
  simpa only [one_mul,mul_assoc,← pow_succ'] using
    mul_le_mul_of_nonneg_right ha (show 0 ≤ (b:ℝ)^100 by positivity)

theorem Cell.size (ht : Cell b t) (hb : 100 ≤ b) :
    ((b^h:ℕ):ℝ)^(99/100:ℝ) ≤ ((grid t).card:ℝ) ∧ (grid t).card ≤ b^h := by
  rw [grid,Fintype.card_piFinset,Nat.cast_prod]
  constructor
  · let S := univ.filter (fun i : Fin h => i.val < stop h)
    have hcard : S.card = stop h := by
      rw [← card_range (stop h)]
      refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ he => Fin.ext he) ?_
      intro j hj
      have hj' := mem_range.mp hj
      exact ⟨⟨j,hj'.trans_le (Nat.sub_le ..)⟩,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩
    calc
      _ ≤ ∏ _i ∈ S, (b:ℝ)^(100/101:ℝ) := by
        rw [prod_const,hcard,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
          ← Real.rpow_mul_natCast (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
        have hc : 9999 * (h:ℝ) ≤ 10000 * stop h := by
          exact_mod_cast (show 9999*h ≤ 10000*stop h by unfold stop; omega)
        linarith
      _ ≤ ∏ i ∈ S, ((t i).card:ℝ) := prod_le_prod₀ (fun _ _ => by positivity)
        fun i hi => length_improved hb ((ht i).2.2 (mem_filter.mp hi).2).2
      _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => by positivity)
        (fun i _ _ => Nat.one_le_cast.mpr (ht i).2.1)
  · refine (prod_le_prod (g := fun _ => b) (fun i _ => ?_)).trans_eq (by simp)
    obtain ⟨l,u,e,hu⟩ := (ht i).1
    rw [e,Nat.card_Icc]
    omega

def DistCell (b h : ℕ) (A c : ℝ) :=
  ∀ (t : Fin h → Finset ℕ) (hp : 0 < h) (u : ℕ) (a : ℤ),
    Cell b t → u ∈ t ⟨0,hp⟩ → u.Coprime b →
    let B := slice t ⟨0,hp⟩ u
    let X := b^h
    ∑ d ∈ Pc4.mods X (a.natAbs*b), |discrepancy B (value b) b a d| ≤
      A * B.card * exp (-c * sqrt (log X))

theorem dist_cell (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∃ A c : ℝ, ∃ H : ℕ, 0 < A ∧ 0 < c ∧ 2 ≤ H ∧ ∀ h ≥ H, DistCell b h A c := by
  obtain ⟨A,c,H,ha,hc,hH,hap⟩ := PCDist.uniform_top grh hb
  refine ⟨A,c,H,ha,hc,hH,?_⟩
  intro h hh t hp u a ht hu huc
  cases h with
  | zero => omega
  | succ n =>
    choose l v hv using (fun i => (ht i).1)
    have he : t = (fun i => Icc (l i) (v i)) := funext (fun i => (hv i).1)
    have hf (i : Fin (n+1)) (hi : i.val ≤ n-n/100000) :=
      ((ht i).2.2 (by unfold stop; omega)).1
    rw [he] at hu hf ⊢
    exact hap n l v u a hh (fun i => (hv i).2) (mem_Icc.mp hu).2 huc hf

theorem prime_nn (n) : 0 ≤ Pc4.primeW n := by
  unfold Pc4.primeW
  split
  · next hp => exact log_nonneg (Nat.one_le_cast.mpr hp.pos)
  · exact le_rfl

theorem prime_ub {n X : ℕ} (hn : n < X) : Pc4.primeW n ≤ log X := by
  unfold Pc4.primeW
  split
  · next hp => exact log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hn.le)
  · exact log_nonneg (Nat.one_le_cast.mpr (by omega))

theorem count_weight {X : ℕ} {α : Type} (q : Finset α) (v Y : α → ℕ) (N e : ℤ)
    (hv : ∀ x ∈ q, v x < X) (hy : ∀ x ∈ q, (Y x:ℤ) = N + e * (v x:ℤ) ∧ Y x < X) :
    let r := q.filter (fun x => (v x).Prime ∧ 2 ≤ N + e * (v x:ℤ) ∧
      (N + e * (v x:ℤ)).natAbs.Prime)
    (∑ x ∈ q, primeW (v x) * primeW (Y x)) ≤ (r.card:ℝ) * log X ^ 2 := by
  intro r
  rw [← nsmul_eq_mul,← sum_const]
  unfold r
  rw [sum_filter]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨eq,ht⟩ := hy x hx
  rw [← eq,Int.natAbs_natCast]
  split
  · rw [sq]
    exact mul_le_mul (prime_ub (hv x hx)) (prime_ub ht) (prime_nn _)
      ((prime_nn _).trans (prime_ub (hv x hx)))
  · next h =>
    have he : ¬ (v x).Prime ∨ ¬ (Y x).Prime := or_iff_not_imp_left.mpr fun hn hy =>
      h ⟨not_not.mp hn,by exact_mod_cast hy.two_le,hy⟩
    rcases he with hn|hn <;> simp [primeW,hn]

def PrimePairs (b h : ℕ) (C : ℝ) : Prop :=
  ∀ (t : Fin h → Finset ℕ) (N e : ℤ) (Y : (Fin h → ℕ) → ℕ),
    Cell b t → N ≠ 0 → N.natAbs ≤ 2*b^h → (e = -1 ∨ e = 1) →
    (∀ x ∈ grid t, (Y x:ℤ) = N + e * value b x ∧ Y x < b^h) →
    (∑ x ∈ grid t, primeW (value b x) * primeW (Y x)) ≤ C * sing N.natAbs * (grid t).card

set_option maxHeartbeats 800000 in
theorem prime_pairs {A c : ℝ} (hb : 100 ≤ b) (hp : 0 < h) (ha : 0 < A) (hap : DistCell b h A c)
    (hup : Cap b (b^h) A c) : PrimePairs b h (pc (inflation b)) := by
  intro t N e Y ht hn hu he hy
  let X := b^h
  let D := (grid t).card
  let j : Fin h := ⟨0,hp⟩
  let U := (t j).filter (fun u : ℕ => u.Coprime b ∧ Int.gcd (N + e * u) (b:ℤ) = 1)
  let ρ : ℝ := U.card / ((t j).card:ℝ)
  have hx : 1 < X := one_lt_pow₀ (by omega : 1 < b) hp.ne'
  have hm : 0 < ((t j).card:ℝ) := Nat.cast_pos.mpr (ht j).2.1
  have hr : ρ ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr (card_filter_le ..))
  have hv (x) (hx : x ∈ grid t) : value b x < X := value_lt b x (ht.lt hx)
  have hi : Set.InjOn (value b) (grid t : Set (Fin h → ℕ)) :=
    fun _ hx _ hy he => val_inj (by omega) (ht.lt hx) (ht.lt hy) he
  have hR (x) (hx : x ∈ grid t) :
      value b x < X ∧ 0 ≤ N + e * (value b x:ℤ) ∧ N + e * (value b x:ℤ) < X := by
    rw [← (hy x hx).1]
    exact ⟨hv x hx,by omega,by exact_mod_cast (hy x hx).2⟩
  have hs := ap_split (b:=b) (X:=X) (N:=N) (c:=c) t j (value b) he ha
    hm (fun x hx => val_mod hp x (ht.lt hx))
    (fun u hu a => hap t hp u a ht (mem_filter.mp hu).1 (mem_filter.mp hu).2.1)
  obtain ⟨I,w,hw,htot,_,_,hc⟩ := ap_trim (N:=N)
    (M:=ρ * ((b:ℝ)/b.totient) * D) (R:=A * (D:ℝ) * exp (-c * sqrt (log X)))
    hi hb hx he hn hu hR hs
  obtain ⟨hd,hd'⟩ := ht.size hb
  have hr0 : 0 ≤ ρ := by unfold ρ; positivity
  exact (count_weight (grid t) _ Y N e hv hy).trans
    (hup N.natAbs D _ _ (Int.natAbs_pos.mpr hn) hu (by positivity)
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) hr).trans (phi_upper hb))
        (by positivity)) hd hd' I w (fun x hx => (hw x hx).2.2.2.1) htot hc)

theorem prime_late (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∀ᶠ h : ℕ in atTop, PrimePairs b h (pc (inflation b)) := by
  obtain ⟨A,c,H,ha,hc,hH,hap⟩ := dist_cell grh hb
  obtain ⟨T,hT⟩ := eventually_atTop.mp (cap_late hb ha hc)
  filter_upwards [eventually_ge_atTop (max H T)] with h hh
  have ht : T ≤ b^h := (show T ≤ h by omega).trans
    (h.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  exact prime_pairs hb (by omega) ha (hap h (by omega)) (hT _ ht)

end
end SphMS.SpherePC
