import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutExpansion

/-! Adapted from logtrusoul's RoughSemiprimeJointTenth/SieveWeights.lean at
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace Wang2.Layer
open Pack (Weight Ready)
open WangS1.Split (block_half rough_cut block_cost liftSeed)
variable (P : Layer) {k L : ℕ} {s : Weight} {η : ℝ} {u : Bool}

def tested (u : Bool) (k : ℕ) (η : ℝ) (L : ℕ) : Weight :=
  Sort.outer (Sort.guard P.Θ) u k (P.D u L) (P.primes η L)

lemma tested_ne (u : Bool) {n : ℕ} (h : P.tested u k η L n ≠ 0) :
    P.large u η L n ≠ 0 := by
  cases u
  · exact (Cut.weight_ne h).2
  · exact h

lemma tested_le (u : Bool) (n : ℕ) : |P.tested u k η L n| ≤ 1 := by
  cases u
  · exact Cut.weight_abs_le_one _ _ _ _
  · exact rosserArithmeticWeight_abs_le_one _ _ _ _

lemma unit (u : Bool) (hs : Seed η L s) : Pack.Unit L (s * P.tested u k η L) := by
  have hP : HasPrimeSupport (P.primes η L) (P.tested u k η L) :=
    fun _ hn => P.outer_prime u _ (P.tested_ne u hn)
  exact Pack.Unit.times (fun _ hd => prime_support_coprime
    (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime hd)
    (fun _ hd => prime_support_coprime (fun _ hp => (band_mem.mp hp).2.2.1) hP hd)

lemma small (u : Bool) (hs : Seed η L s) : Pack.Small 1 (s * P.tested u k η L) :=
  convolution_abs_le_divisors_pow (J:=0) (K:=0)
    (fun n => by simpa only [pow_zero] using hs.bounded n)
    (fun n => by rw [pow_zero]; exact P.tested_le u n)

lemma supported (u : Bool) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Supported (total k) (s * P.tested u k η L) := by
  intro d hd
  by_contra hn
  obtain ⟨x,y,rfl,hx,hy⟩ := Pack.mul_item (f:=s) (g:=P.tested u k η L) hn
  have hl := not_not.mp (mt (hs.support x) hx)
  have hr := not_not.mp (mt (P.outer_support u η (L:=L) y) (P.tested_ne u hy))
  exact hd ⟨hl.1.mul hr.1,(Nat.mul_le_mul hl.2 hr.2).trans (P.total_budget u hu)⟩

lemma capped (u : Bool) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Pack.Capped (2^k) (58205/100000) (s * P.tested u k η L) := by
  intro n hn
  have hh := not_not.mp (mt (P.supported u hu hs n) hn)
  exact ⟨by positivity,(Nat.cast_le.mpr hh.2).trans (Nat.floor_le (by positivity))⟩

lemma layer_frame (η : ℝ) (hu : L ≤ 2^k) (hd : 2 ≤ P.D u L) :
    Sort.Frame (P.level u + 2/100000) k (P.D u L) (P.primes η L) := by
  have h1 := dyadic_one k
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have ht : (1:ℝ) ≤ (2:ℝ)^k := by simpa using h1
  have hl := (P.range_level u).1
  have hD : (P.D u L:ℝ) ≤ (2^k:ℝ)^(P.level u) :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(P.level u))).trans
      (Real.rpow_le_rpow (by positivity) hm hl.le)
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ P.primes η L) : (p:ℝ) ≤ (2^k:ℝ)^P.z :=
    (band_mem.mp h).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm P.zpos.le)
  exact ⟨hd,hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith)),
    Nat.cast_le.mp (hD.trans (hs (by linarith [(P.range_level u).2]))),
    fun _ h => (band_info h).1,fun p h =>
      (hp p h).trans (Real.rpow_le_rpow_of_exponent_le ht P.zhi),
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by linarith [P.zhi])))⟩

lemma both_ready (hη : 0 < η) :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ (u : Bool) (s : Weight), Seed η L s → Ready k L J (s * P.tested u k η L) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hd := eventually_all.mpr (fun u => (floor_power_tendsto
    (P.range_level u).1).eventually_ge_atTop 2)
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη', eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd' L h2 hl hu u s hs
  have hp (p : ℕ) (hm : p ∈ P.primes η L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  refine ⟨P.unit u hs,P.small u hs,P.capped u hu hs,?_⟩
  refine Sort.raw P (P.layer_frame η hu (hd' L hl u)) hk hη' (le_refl R)
    (fun p hm => (hp p hm).le) ?_ (by omega) hc s ?_ ?_
  · intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa using hs.bounded n
  intro n hn
  have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn
    (by simp [liftSeed,hs.support n (by omega)]))
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

end Wang2.Layer
end
