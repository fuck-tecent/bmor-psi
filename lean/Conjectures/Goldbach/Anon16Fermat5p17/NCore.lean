import Conjectures.Goldbach.Anon16Fermat5p17.A043
import Conjectures.Goldbach.Anon16Fermat5p17.NRows
import Mathlib.Data.Nat.Prime.Factorial

namespace Fermat517.NormCert

/- Kronecker substitution for traces in ℤ[X]/(X^17-2).
For the range used by the certificates each coefficient is much smaller
than half the radix. Reducing the packed power modulo the packed relation
then taking its low digit recovers the constant term exactly. -/

def Bpack : ℤ := nB

def centered (r b : ℤ) : ℤ := (r + b / 2) % b - b / 2

def weight : List ℤ → ℕ
  | [] => 0
  | a::u => a.natAbs + weight u

theorem weight_add (u v : List ℤ) : weight (plus u v) ≤ weight u + weight v := by
  induction u generalizing v with
  | nil => simp [plus,weight]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,weight]
    | cons b v =>
      rw [plus,weight,weight,weight]
      have := ih v
      have := Int.natAbs_add_le a b
      omega

theorem weight_scale (a : ℤ) (u : List ℤ) :
    weight (u.map (a * ·)) = a.natAbs * weight u := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => rw [List.map_cons,weight,weight,Int.natAbs_mul,ih,Nat.mul_add]

theorem weight_times (u v : List ℤ) : weight (times u v) ≤ weight u * weight v := by
  induction u with
  | nil => simp [times,weight]
  | cons a u ih =>
    rw [times,weight,Nat.add_mul]
    refine le_trans (weight_add _ _) ?_
    rw [weight_scale,weight,Int.natAbs_zero,Nat.zero_add]
    exact Nat.add_le_add_left ih _

theorem weight_append (u v : List ℤ) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => rw [List.cons_append,weight,weight,ih,Nat.add_assoc]

theorem weight_reduce (u : List ℤ) : weight (reduceOnce u) ≤ 2 * weight u := by
  unfold reduceOnce
  refine le_trans (weight_add _ _) ?_
  have h := weight_append (u.take 17) (u.drop 17)
  rw [List.take_append_drop] at h
  rw [weight_scale,show (2 : ℤ).natAbs = 2 by rfl]
  omega

theorem weight_reps {a : List ℤ} (ha : weight a ≤ 1048576) (k : ℕ) :
    weight (reps a k) ≤ 2097152 ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reps,pow_succ']
    refine le_trans (weight_reduce _) (le_trans (Nat.mul_le_mul_left _ (weight_times _ _)) ?_)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem atInt_bound (b : ℤ) (hb : 1 ≤ b.natAbs) (a : List ℤ) (n : ℕ)
    (h : a.length ≤ n+1) : (atInt a b).natAbs ≤ weight a * b.natAbs ^ n := by
  induction a generalizing n with
  | nil => simp [atInt,weight]
  | cons c u ih =>
    cases n with
    | zero =>
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      simp [hu,atInt,weight]
    | succ n =>
      change (c + b * atInt u b).natAbs ≤ _
      refine le_trans (Int.natAbs_add_le _ _) ?_
      rw [weight,Int.natAbs_mul,Nat.add_mul]
      refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) ?_
      refine le_trans (Nat.mul_le_mul_left _ (ih n (by simp only [List.length_cons] at h; omega))) ?_
      rw [pow_succ',Nat.mul_left_comm]

theorem centered_small {r b : ℤ} (h : 2 * (r.natAbs : ℤ) < b) : centered r b = r := by
  unfold centered
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem centered_congr {r s b : ℤ} (h : r ≡ s [ZMOD b]) :
    centered r b = centered s b := by
  unfold centered
  exact congrArg (· - b / 2) (show (r+b/2) % b=(s+b/2) % b from h.add_right _)

theorem centered_low (u : List ℤ) (hu : weight u ≤ 2097152 ^ 17) :
    centered (atInt u Bpack) Bpack = u.headD 0 := by
  cases u with
  | nil => exact centered_small (by decide +kernel)
  | cons c u =>
    change centered (c+Bpack * atInt u Bpack) Bpack = c
    rw [centered_congr (r := c+Bpack * atInt u Bpack) (s := c) (by
      change (c+Bpack * atInt u Bpack) % Bpack = c % Bpack
      rw [Int.add_mul_emod_self_left])]
    rw [weight] at hu
    apply centered_small
    have : 2 * ((2097152:ℤ)^17) < Bpack := by decide +kernel
    omega

theorem pack_power_aux (u : List ℤ) (k m : ℕ) (hm : Bpack ^ 17 - 2 = (m : ℤ)) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^17-2] := by
  have hb : (Bpack : ZMod m)^17 = 2 := by
    have hz : ((Bpack^17-2 : ℤ) : ZMod m) = 0 := by rw [hm]; simp
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hz
    exact sub_eq_zero.mp hz
  have hcast (v : List ℤ) : (atInt v Bpack : ZMod m) = valAt (Bpack : ZMod m) v := by
    rw [←valAt_int]
    exact valAt_map (Int.castRingHom (ZMod m)) Bpack v
  rw [hm,←ZMod.intCast_eq_intCast_iff, Int.cast_pow,hcast,hcast,reps_val hb]

theorem pack_power (u : List ℤ) (k : ℕ) :
    (atInt u Bpack)^k ≡ atInt (reps u k) Bpack [ZMOD Bpack^17-2] :=
  pack_power_aux u k (((2 ^ 192)^2)^17 - 2) (by decide +kernel)

theorem centered_power (u : List ℤ) (hu : u.length ≤ 17) (hw : weight u ≤ 1048576)
    (k : ℕ) (hk : k ≤ 17) :
    centered (centered (atInt u Bpack ^ k) (Bpack^17 - 2)) Bpack = (reps u k).headD 0 := by
  have h1 : weight (reps u k) ≤ 2097152 ^ 17 :=
    le_trans (weight_reps hw k) (Nat.pow_le_pow_right (by decide +kernel) hk)
  have h2 : (atInt (reps u k) Bpack).natAbs ≤ (2097152^17) * (Bpack.natAbs ^ 16) :=
    le_trans (atInt_bound _ (by decide +kernel) _ 16 (reps_length hu k)) (Nat.mul_le_mul_right _ h1)
  have h3 : 2 * (((2097152^17) * (Bpack.natAbs ^ 16) : ℕ) : ℤ) < Bpack ^ 17 - 2 := by decide +kernel
  rw [centered_congr (pack_power u k),centered_small (b:=Bpack^17-2) (r:=atInt (reps u k) Bpack) (by omega)]
  exact centered_low _ h1

theorem digits_len (m d : ℕ) : (digits m d).length = 17 := by rfl

theorem weight_digs (n m d : ℕ) : weight (digs m d n) ≤ n*m := by
  induction n generalizing d with
  | zero => simp [digs,weight]
  | succ n ih =>
    rw [digs,weight,Nat.succ_mul n m]
    have := Nat.mod_lt d (show 0 < 2*m+1 by omega)
    have := ih (d/(2*m+1))
    omega

def geom (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + r * geom r k

def deval (r m d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => d % (2*m+1) + r * deval r m (d/(2*m+1)) n

theorem at_digs (r n m d : ℕ) :
    atInt (digs m d n) r = (deval r m d n : ℤ) - (m:ℤ) * geom r n := by
  induction n generalizing d with
  | zero => simp [atInt,digs,geom,deval]
  | succ n ih =>
    change ((d % (2*m+1):ℕ):ℤ) - m + r*atInt (digs m (d/(2*m+1)) n) r = _
    rw [ih,geom,deval]
    push_cast
    ring

theorem eval17 (r m d : ℕ) : deval r m d 17 = pack r m d := by
  simp only [deval, Nat.mul_zero, Nat.add_zero]
  rfl

theorem at_digits (r m d : ℕ) :
    atInt (digits m d) r = (pack r m d : ℤ) - (m:ℤ) * geom r 17 := by
  rw [digits,at_digs,eval17]

theorem modB : (nM : ℤ) = Bpack^17 - 2 := by decide +kernel

theorem numx_mod {m : ℕ} (h : m ≤ 60000) (d : ℕ) :
    (numx m d : ℤ) ≡ atInt (digits m d) Bpack [ZMOD nM] := by
  have hc : geom nB 17 = nC := by decide +kernel
  have hu : m*nC ≤ nM := le_trans (Nat.mul_le_mul_right nC h) (by decide +kernel)
  rw [Bpack,at_digits,hc,numx,Int.natCast_emod,Int.natCast_sub (show m*nC ≤ _ by omega),
    Int.natCast_add, Int.natCast_mul]
  change _ % (nM:ℤ) = _ % (nM:ℤ)
  rw [Int.emod_emod,add_sub_right_comm,Int.add_emod_right]

theorem powM_mod (v k : ℕ) : (powM v k : ℤ) ≡ (v:ℤ)^k [ZMOD nM] := by
  induction k with
  | zero => simp [powM]
  | succ k ih =>
    rw [powM,pow_succ]
    change (((powM v k * v % nM : ℕ):ℤ) % nM) = _
    rw [Int.natCast_emod,Int.natCast_mul,Int.emod_emod]
    exact ih.mul_right _

theorem ntPos_eq (v : ℕ) :
    (ntPos v : ℤ) - nt = 17 * centered (centered (v:ℤ) nM) Bpack := by
  let q := (v + nM/2)/nM
  have hc : centered (v:ℤ) nM ≡ ((v + 2*q : ℕ):ℤ) [ZMOD Bpack] := by
    unfold centered
    rw [Int.emod_def]
    have hq : ((v:ℤ) + (nM:ℤ)/2)/nM = (q:ℤ) := by
      unfold q
      push_cast
      rfl
    rw [hq,modB]
    push_cast
    rw [Int.modEq_iff_dvd]
    refine ⟨Bpack^16*(q:ℤ), ?_⟩
    ring
  rw [centered_congr hc]
  change ((17 * ((v + 2*q + nB/2) % nB) : ℕ):ℤ) - ((17*(nB/2):ℕ):ℤ) = _
  unfold centered Bpack
  push_cast
  ring

theorem ntr_eq {m : ℕ} (hm : m ≤ 60000) (d k : ℕ) (hk : k ≤ 17) :
    directTrace (digits m d) k = (ntr (numx m d) k : ℤ) - nt := by
  have hw : weight (digits m d) ≤ 1048576 := by
    exact le_trans (weight_digs _ _ _) (by omega)
  have hc := (powM_mod (numx m d) k).trans ((numx_mod hm d).pow k)
  unfold ntr directTrace
  rw [ntPos_eq,centered_congr hc,modB,centered_power _ (digits_len m d).le hw k hk]

theorem traceN_eq {m : ℕ} (hm : m ≤ 60000) (d k : ℕ) (hk : k ≤ 17) :
    traceNat (digits m d) k = ntr (numx m d) k := by
  rw [traceNat,ntr_eq hm d k hk,sub_add_cancel,Int.toNat_natCast]

end Fermat517.NormCert

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part044.
The proof of interval coverage uses the checked packed trace evaluation. -/
namespace Fermat517.NormCert

def compositeRun (k : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => 1 < d && d < k && k % d == 0 && compositeRun (k+1) ds

theorem run_prime {k p : ℕ} {ds : List ℕ} (ok : compositeRun k ds = true)
    (hp : p.Prime) (h : k ≤ p) : k + ds.length ≤ p := by
  induction ds generalizing k with
  | nil => simpa
  | cons d ds ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hn : k ≠ p := by
      intro hkp
      subst k
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.1.2) with he|he <;> omega
    have hv := ih ok.2 (by omega)
    simp only [List.length_cons]
    omega

theorem powers_sound {p q n : ℕ} {us : List (ℕ × List ℤ)} (hp : p.Prime)
    (ok : checkPowers p q us n = true) (f : ℕ) (hb : q*p^f ≤ 6250000) :
    rootCheck p (q*p^f) us = true := by
  induction n generalizing q f with
  | zero =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with hh'|⟨hr,ht⟩
    · omega
    cases f with
    | zero => simpa using hr
    | succ f =>
      rw [pow_succ', ← mul_assoc] at hb ⊢
      exact ih ht f hb

def Covered (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p < hi → ∀ f : ℕ, p^(f+1) ≤ 6250000 →
    ∃ us : List (ℕ × List ℤ), us.length ≤ 17 ∧
      (∀ u ∈ us, validNorm u = true) ∧ rootCheck p (p^(f+1)) us = true

theorem Covered.join {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro p hp hl hu
  by_cases h : p < b
  · exact u p hp hl h
  · exact v p hp (by omega) hu

end Fermat517.NormCert

namespace Fermat517.NormCert

set_option maxRecDepth 9000 in
theorem small_dvd : small ∣ Nat.factorial 2500 :=
  Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem gaps_prime {a p n : ℕ} (h : gaps a n = true) (hp : p.Prime)
    (h0 : 2500 < p) (hl : a ≤ p) : a + n ≤ p := by
  induction n generalizing a with
  | zero => simpa
  | succ n ih =>
    simp only [gaps, Bool.and_eq_true, bne_iff_ne] at h
    have hne : a ≠ p := by
      rintro rfl
      apply h.1
      rw [Nat.gcd_comm]
      apply (hp.coprime_iff_not_dvd.mpr ?_).gcd_eq_one
      intro hd
      exact (not_le.mpr h0) (hp.dvd_factorial.mp (hd.trans small_dvd))
    have ht := ih h.2 (by omega)
    omega

theorem pmod_spec (p e : ℕ) : pmod p e = 2^e % p := by
  have hh (f : ℕ) : (2^(f/256) % p)^256 * 2^(f % 256) % p = 2^f % p := by
    have h := ((Nat.mod_modEq (2^(f/256)) p).pow 256).mul_right (2^(f % 256))
    rw [←pow_mul,←pow_add,Nat.mul_comm (f/256),Nat.div_add_mod] at h
    exact h
  have he : e/65536 = e/256/256 := by rw [Nat.div_div_eq_div_mul]
  unfold pmod
  dsimp only
  rw [he,hh,hh]

theorem ii_spec (p : ℕ) : ii p =
    ((List.range 17).find? (fun i => (1+i*(p-1)) % 17 == 0)).getD 0 := by
  have h : ∀ n : Fin 17, (16*n.val^15) % 17 =
      ((List.range 17).find? (fun i => (1+i*n.val) % 17 == 0)).getD 0 := by decide +kernel
  have hr : (fun i : ℕ => (1+i*(p-1)) % 17 == 0) =
      (fun i : ℕ => (1+i*((p-1) % 17)) % 17 == 0) := by
    funext i
    have hm : (1+i*((p-1) % 17)) % 17 = (1+i*(p-1)) % 17 :=
      ((Nat.mod_modEq (p-1) 17).mul_left i).add_left 1
    rw [hm]
  rw [hr]
  exact h ⟨(p-1) % 17, Nat.mod_lt _ (by decide)⟩

theorem geo_spec (r : ℕ) : geo r = geom r 17 := by
  simp only [geom, Nat.mul_zero, Nat.add_zero]
  rfl

theorem evalVanishing {p m d r : ℕ}
    (h : pack r m d % p = m * geo r % p) :
    atInt (digits m d) r % (p:ℤ) = 0 := by
  rw [geo_spec] at h
  rw [at_digits,←Int.natCast_mul]
  have he : (pack r m d : ℤ) ≡ (((m * geom r 17 : ℕ)):ℤ) [ZMOD p] := by
    change _ % (p:ℤ) = _ % (p:ℤ)
    rw [←Int.natCast_emod,←Int.natCast_emod,h]
  exact Int.emod_eq_zero_of_dvd (Int.modEq_iff_dvd.mp he.symm)

theorem singleRoot_spec {p m d : ℕ} (h0 : 2500 < p) (h : singleRoot p m d = true) :
    rootCheck p p [(p,digits m d)] = true := by
  have h2 : p ≠ 2 := by omega
  simp only [singleRoot, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,pmod_spec,ii_spec] at h
  simp only [rootCheck, beq_iff_eq, ite_eq_right h2, ite_eq_right h.1.1,
    List.filter_cons,decide_eq_true_eq, le_refl,ite_true,List.filter_nil,List.any_cons,
    Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨h.1.2, Or.inl (evalVanishing h.2)⟩

def PrimeOK (p : ℕ) : Prop :=
  ∃ us : List (ℕ × List ℤ), us.length ≤ 17 ∧
    (∀ u ∈ us, validNorm u = true) ∧ rootCheck p p us = true

theorem empty_spec {p : ℕ} (h0 : 2500 < p) (h1 : (p-1) % 17 = 0)
    (h : pmod p ((p-1)/17) ≠ 1) : PrimeOK p := by
  have h2 : p ≠ 2 := by omega
  rw [pmod_spec] at h
  refine ⟨[],by decide,by simp,?_⟩
  simp only [rootCheck, beq_iff_eq, ite_eq_right h2,ite_eq_left h1,
    Bool.or_eq_true,bne_iff_ne]
  exact Or.inl h

end Fermat517.NormCert

namespace Fermat517.NormCert

def unpack (p z : ℕ) := (p, digits (radius z) (vector z))

theorem prod_size (p : ℕ) (zs : List ℕ) :
    (allProd (zs.map (unpack p))).length ≤ 17 := by
  induction zs with
  | nil => simp [allProd]
  | cons z zs ih =>
    rw [List.map_cons,allProd,reduceOnce]
    refine le_trans (plus_length _ _) ?_
    simp only [List.length_map, List.length_drop, List.length_take]
    have := times_length (unpack p z).2 (allProd (zs.map (unpack p)))
    have : (unpack p z).2.length = 17 := digits_len _ _
    omega

theorem prod_bound (p : ℕ) (zs : List ℕ) (hz : ∀ z ∈ zs, radius z ≤ 60000) :
    weight (allProd (zs.map (unpack p))) ≤ 2097152 ^ zs.length := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [List.map_cons,allProd,List.length_cons,pow_succ']
    refine le_trans (weight_reduce _) (le_trans (Nat.mul_le_mul_left _ (weight_times _ _)) ?_)
    rw [←Nat.mul_assoc]
    have hw : weight (unpack p z).2 ≤ 1048576 := by
      exact le_trans (weight_digs 17 _ _) (by have := hz z List.mem_cons_self; omega)
    exact Nat.mul_le_mul (by omega) (ih fun t ht => hz t (List.mem_cons_of_mem z ht))

theorem prod_mod (p : ℕ) (zs : List ℕ) (hz : ∀ z ∈ zs, radius z ≤ 60000) :
    (pProduct zs : ℤ) ≡ atInt (allProd (zs.map (unpack p))) Bpack [ZMOD nM] := by
  have hb : (Bpack : ZMod nM)^17 = 2 := by
    have h : ((Bpack^17-2 : ℤ) : ZMod nM) = 0 := by rw [←modB]; simp
    rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at h
    exact sub_eq_zero.mp h
  have hcast (v : List ℤ) : (atInt v Bpack : ZMod nM) = valAt (Bpack : ZMod nM) v := by
    rw [←valAt_int]
    exact valAt_map (Int.castRingHom (ZMod nM)) Bpack v
  induction zs with
  | nil => simp [pProduct,allProd,atInt]
  | cons z zs ih =>
    have hu := numx_mod (hz z List.mem_cons_self) (vector z)
    have ht := ih fun t ht => hz t (List.mem_cons_of_mem z ht)
    rw [pProduct, Int.natCast_emod]
    have hred (x : ℤ) : x % nM ≡ x [ZMOD nM] := Int.emod_emod _ _
    refine (hred _).trans ?_
    rw [Int.natCast_mul,List.map_cons,allProd]
    refine (hu.mul ht).trans ?_
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,hcast,hcast,hcast,
      valAt_reduce hb,valAt_times]
    rfl

theorem extract_ok {p n y : ℕ} (v : List ℤ) (hl : v.length ≤ n)
    (hw : weight v ≤ 2097152^17)
    (hy : (y:ℤ) = atInt v Bpack + (↑(nB/2 : ℕ):ℤ) * geom nB n)
    (he : extract p y n = true) : v.all (fun c => c % (p : ℤ) == 0) = true := by
  induction v generalizing n y with
  | nil => rfl
  | cons c v ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [List.length_cons] at hl
      rw [weight] at hw
      simp only [extract,Bool.and_eq_true,beq_iff_eq] at he
      let w : ℤ := atInt v Bpack + (↑(nB/2 : ℕ):ℤ) * geom nB n
      have h0 : 2097152^17 < nB/2 := by decide +kernel
      have h1 : 2 * (nB/2) = nB := by decide +kernel
      have h2 : 0 ≤ c + ((nB/2:ℕ):ℤ) := by omega
      have h3 : c + ((nB/2:ℕ):ℤ) < (nB:ℤ) := by omega
      have hh : (y:ℤ) = c + ((nB/2:ℕ):ℤ) + (nB:ℤ)*w := by
        rw [hy,geom]
        change c + Bpack * atInt v Bpack + _ = _
        rw [Int.natCast_add,Int.natCast_one,Int.natCast_mul]
        unfold w Bpack
        ring
      have hlo : ((y % nB : ℕ):ℤ) = c + ((nB/2:ℕ):ℤ) := by
        rw [Int.natCast_emod,hh,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h2 h3]
      have hhi : ((y/nB : ℕ):ℤ) = w := by
        have hB : (0:ℤ) < nB := by decide +kernel
        rw [Int.natCast_ediv,hh,Int.add_mul_ediv_left _ _ hB.ne',
          Int.ediv_eq_zero_of_lt h2 h3,zero_add]
      rw [List.all_cons,Bool.and_eq_true,beq_iff_eq]
      refine ⟨?_,ih (by omega) (by omega) hhi he.2⟩
      have hm : ((y % nB:ℕ):ℤ) ≡ ((nB/2:ℕ):ℤ) [ZMOD p] := by
        change _ % (p:ℤ) = _ % (p:ℤ)
        rw [←Int.natCast_emod,←Int.natCast_emod,he.1]
      rw [hlo] at hm
      have hd := Int.modEq_iff_dvd.mp hm.symm
      rw [add_sub_cancel_right] at hd
      exact Int.emod_eq_zero_of_dvd hd

theorem prod_ok (p : ℕ) (zs : List ℕ) (hl : zs.length ≤ 17)
    (hz : ∀ z ∈ zs, radius z ≤ 60000)
    (he : extract p ((pProduct zs + nB/2*nC) % nM) 17 = true) :
    (allProd (zs.map (unpack p))).all (fun c => c % (p : ℤ) == 0) = true := by
  have hw := le_trans (prod_bound p zs hz) (Nat.pow_le_pow_right (by decide) hl)
  refine extract_ok _ (prod_size p zs) hw ?_ he
  have h1 := le_trans (atInt_bound Bpack (by decide) _ 16 (prod_size p zs))
    (Nat.mul_le_mul_right _ hw)
  have h2 : 2097152^17 * Bpack.natAbs ^ 16 ≤ nB/2*nC := by decide +kernel
  have h3 : 2097152^17 * Bpack.natAbs ^ 16 + nB/2*nC < nM := by decide +kernel
  have hc : geom nB 17 = nC := by decide +kernel
  rw [hc,←Int.natCast_mul,Int.natCast_emod,Int.natCast_add]
  have hh := (prod_mod p zs hz).add_right (↑(nB/2*nC : ℕ):ℤ)
  refine Eq.trans hh (Int.emod_eq_of_lt (by omega) (by omega))

end Fermat517.NormCert
