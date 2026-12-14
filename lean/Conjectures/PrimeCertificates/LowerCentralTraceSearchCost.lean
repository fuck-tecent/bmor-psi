import Mathlib

namespace PrimeCentralTrace

open Finset

private theorem two_dvd_pow {j : ℕ} (hj : 0 < j) : 2 ∣ (2:ℕ)^j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact ⟨2^t, by rw [pow_succ, Nat.mul_comm]⟩

private theorem coprime_odd_pow {n j : ℕ} (hn : n % 2 = 1) : n.Coprime (2^j) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero,hn]; decide)).symm.pow_right _

private theorem distinct_prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)

private theorem choose_aux_primes (A E K k : ℕ) (hK : 2 ≤ K) (hk : K+1 < 2^k)
    (H : ∀ m a : ℕ, 2 ≤ m → a < m → a.Coprime m →
      ∃ s : ℕ, s.Prime ∧ s % m = a ∧ s ≤ A*m^E) :
    ∃ q : Fin (2*K+1) → ℕ, Function.Injective q ∧
      ∀ i, (q i).Prime ∧ 2*K+1 < q i ∧ q i ≤ A*(2^(k+4))^E := by
  let B : ℕ := 2^(k+3)
  let r : Fin (2*K+1) → ℕ := fun i => B + 2*i.val+1
  have hB : B = 8*2^k := by dsimp [B]; rw [pow_add]; ring
  have hM : (2 : ℕ)^(k+4) = 2*B := by dsimp [B]; rw [show k+4 = (k+3)+1 by omega, pow_succ, Nat.mul_comm]
  have hB2 : B % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_pow (by omega))
  have hr (i : Fin (2*K+1)) : r i < 2^(k+4) := by
    have hi := i.isLt
    dsimp [r]
    omega
  have haux (i : Fin (2*K+1)) : ∃ q : ℕ, q.Prime ∧ q % 2^(k+4) = r i ∧
      q ≤ A*(2^(k+4))^E :=
    H _ _ (by omega) (hr i) (coprime_odd_pow (by dsimp [r]; omega))
  choose q hq using haux
  refine ⟨q, ?_, ?_⟩
  · intro i j he
    have hsame := (hq i).2.1.symm.trans (he ▸ (hq j).2.1)
    exact Fin.ext (by dsimp [r] at hsame; omega)
  · intro i
    have hge := Nat.mod_le (q i) (2^(k+4))
    rw [(hq i).2.1] at hge
    exact ⟨(hq i).1, by dsimp [r] at hge; omega, (hq i).2.2⟩

private theorem aux_coprime {K q : ℕ} (i : Fin (2*K+1)) (hq : q.Prime) (hbig : 2*K+1 < q) :
    (q + 2*i.val - (2*K+1)).Coprime q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  rintro ⟨v,hv⟩
  have hi := i.isLt
  have hlo : 0 < q + 2*i.val - (2*K+1) := by omega
  have hhi : q + 2*i.val - (2*K+1) < 2*q := by omega
  have hne : q + 2*i.val - (2*K+1) ≠ q := by omega
  rcases lt_trichotomy v 1 with hv0 | rfl | hv2
  · have hvz : v = 0 := by omega
    simp [hvz] at hv
    omega
  · simp at hv
    contradiction
  · have hh := Nat.mul_le_mul_left q (show 2 ≤ v by omega)
    omega

end PrimeCentralTrace

open PrimeCentralTrace Finset

theorem Conjectures.PrimeCertificates.LowerCentralTraceSearchCost : (by
  classical
  exact ∀ A E : ℕ, 1 ≤ A → 1 ≤ E →
    (∀ m a : ℕ, 2 ≤ m → a < m → a.Coprime m →
      ∃ s : ℕ, s.Prime ∧ s % m = a ∧ s ≤ A * m^E) →
    ∃ D : ℕ, 0 < D ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ p : ℕ, p.Prime ∧ 100 * (K+1)^4 < p ∧
        p.size ≤ D * K * (K+1).size ∧
        p.size ≤ D * (2*K+1) * p.size.size ∧
        ∀ t : ℤ, Even t → t.natAbs ≤ 2*K →
          t^2 ≤ 4*(p : ℤ) ∧ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧
            (p : ℤ) + 1 - t = 2 * (d : ℤ) * (e : ℤ)) := by
  classical
  intro A E hA hE H
  let F := A.size + 5*E
  let D := A.size + E*(4*F+11) + 1
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro K hK
  let k := (K+1).size
  have hk : K+1 < 2^k := Nat.lt_size_self _
  have hk₀ : 0 < k := Nat.size_pos.mpr (by omega)
  obtain ⟨q,hqinj,hq⟩ := choose_aux_primes A E K k hK hk H
  have hqexp (i : Fin (2*K+1)) : q i < 2^(F*k) := by
    have hB : k+4 ≤ 5*k := by omega
    have ha : A.size ≤ A.size*k := by
      simpa using Nat.mul_le_mul_left A.size (show 1 ≤ k by omega)
    calc
      _ ≤ A*(2^(k+4))^E := (hq i).2.2
      _ < 2^A.size * (2^(k+4))^E :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (by positivity)
      _ = 2^(A.size+(k+4)*E) := by rw [← pow_mul (2:ℕ) (k+4) E, ← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have he := Nat.mul_le_mul_right E hB
        dsimp [F]
        nlinarith only [ha,he]
  let r : Fin (2*K+1) → ℕ := fun i => q i+2*i.val-(2*K+1)
  have hc (i : Fin (2*K+1)) : (r i).Coprime (q i) :=
    aux_coprime i (hq i).1 (hq i).2.1
  let Q0 : ℕ := ∏ i : Fin (2*K+1), q i
  have hdivQ (i : Fin (2*K+1)) : q i ∣ Q0 :=
    Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hQ : 0 < Q0 := by
    dsimp [Q0]
    exact Finset.prod_pos (fun i _ => (hq i).1.pos)
  have hQexp : Q0 ≤ 2^(F*k*(2*K+1)) := by
    calc
      _ ≤ ∏ _i : Fin (2*K+1), (2:ℕ)^(F*k) := by
        exact Finset.prod_le_prod (fun i _ => (hqexp i).le)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  let a0 := Nat.chineseRemainderOfFinset r q Finset.univ
    (fun i _ => (hq i).1.ne_zero)
    (fun i _ j _ hij => distinct_prime_coprime (hq i).1 (hq j).1 (fun he => hij (hqinj he)))
  let X := K+(F+8)*k+1
  let Y : ℕ := 2^X
  let P : ℕ := 2^(X+1)
  have hXP : 0 < X := by dsimp [X]; omega
  have hY : 2 ≤ Y := by
    dsimp [Y]
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ X by omega)
  have hP : P = 2*Y := by dsimp [P,Y]; rw [pow_succ, Nat.mul_comm]
  have hoddY : (Y+1) % 2 = 1 := by
    have hev := Nat.dvd_iff_mod_eq_zero.mp (two_dvd_pow hXP)
    change Y % 2 = 0 at hev
    omega
  have odd_q (i : Fin (2*K+1)) : q i % 2 = 1 := by
    obtain ⟨e,he⟩ := (hq i).1.odd_of_ne_two (by have := (hq i).2.1; omega)
    omega
  have hPco : P.Coprime Q0 := by
    apply Nat.coprime_prod_right_iff.mpr
    exact fun i _ => (coprime_odd_pow (j := X+1) (odd_q i)).symm
  let b0 := Nat.chineseRemainder hPco (Y+1) a0.val
  let M := P*Q0
  let a := b0.val
  have haP : a ≡ Y+1 [MOD P] := b0.property.1
  have haq (i : Fin (2*K+1)) : a ≡ r i [MOD q i] :=
    (b0.property.2.of_dvd (hdivQ i)).trans (a0.property i (Finset.mem_univ i))
  have ha : a < M := Nat.chineseRemainder_lt_mul hPco _ _ (by dsimp [P]; positivity) hQ.ne'
  have hco : a.Coprime M := by
    apply Nat.Coprime.mul_right
    · change Nat.gcd a P = 1
      rw [haP.gcd_eq]
      exact coprime_odd_pow hoddY
    · apply Nat.coprime_prod_right_iff.mpr
      intro i _
      change Nat.gcd a (q i) = 1
      rw [(haq i).gcd_eq]
      exact hc i
  have hM : 2 ≤ M := by
    dsimp [M]
    calc
      2 ≤ P := by omega
      _ ≤ P*Q0 := by simpa using Nat.mul_le_mul_left P (show 1 ≤ Q0 by omega)
  obtain ⟨p,hp,hpa,hpexp⟩ := H M a hM ha hco
  have hpM : p ≡ a [MOD M] := by
    show p % M = a % M
    rw [hpa, Nat.mod_eq_of_lt ha]
  have hpP : p ≡ Y+1 [MOD P] :=
    (hpM.of_dvd (dvd_mul_right P Q0)).trans haP
  have hpY : Y+1 ≤ p := by
    change p % P = (Y+1) % P at hpP
    have heq : p % P = Y+1 := hpP.trans (Nat.mod_eq_of_lt (by omega))
    simpa only [heq] using Nat.mod_le p P
  have hYbig : 100*(K+1)^4 < Y := by
    have hpow : (K+1)^4 < (2^k)^4 := Nat.pow_lt_pow_left hk (by decide)
    calc
      _ ≤ 2^7 * (K+1)^4 := Nat.mul_le_mul_right _ (by decide)
      _ < 2^7 * (2^k)^4 := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = 2^(7+4*k) := by rw [← pow_mul (2:ℕ) k 4, ← pow_add, Nat.mul_comm k 4]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [X]
        rw [Nat.add_mul]
        omega
  have hAexp : p < 2^(A.size+E*(X+1+F*k*(2*K+1))) := by
    have hM' : M ≤ 2^(X+1+F*k*(2*K+1)) := by
      dsimp [M,P]
      rw [pow_add (2:ℕ) (X+1) (F*k*(2*K+1))]
      exact Nat.mul_le_mul_left _ hQexp
    calc
      _ ≤ A*M^E := hpexp
      _ ≤ A*(2^(X+1+F*k*(2*K+1)))^E := by gcongr
      _ < 2^A.size*(2^(X+1+F*k*(2*K+1)))^E :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (by positivity)
      _ = _ := by rw [← pow_mul (2:ℕ) (X+1+F*k*(2*K+1)) E, ← pow_add, Nat.mul_comm E]
  have exp_le : A.size+E*(X+1+F*k*(2*K+1)) ≤ D*K*k := by
    have hKk : 2 ≤ K*k := hK.trans (by
      simpa using Nat.mul_le_mul_left K (show 1 ≤ k by omega))
    have hX : X+1 ≤ (F+11)*K*k := by
      have h1 : K ≤ K*k := by simpa using Nat.mul_le_mul_left K (show 1 ≤ k by omega)
      have h2 : (F+8)*k ≤ (F+8)*K*k := by
        gcongr
        simpa using (show 1 ≤ K by omega)
      dsimp [X]
      nlinarith only [h1,h2,hKk]
    have h3 : F*k*(2*K+1) ≤ 3*F*K*k := by
      calc
        _ ≤ F*k*(3*K) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h4 : X+1+F*k*(2*K+1) ≤ (4*F+11)*K*k := by
      nlinarith only [hX,h3]
    have hamin : A.size ≤ A.size*(K*k) := by
      simpa using Nat.mul_le_mul_left A.size (show 1 ≤ K*k by omega)
    have hE' := Nat.mul_le_mul_left E h4
    dsimp [D]
    nlinarith only [hamin,hE']
  have hsize : p.size ≤ D*K*k := Nat.size_le.mpr
    (hAexp.trans_le (Nat.pow_le_pow_right (by decide) exp_le))
  have hpK : K < p.size := Nat.lt_size.mpr (by
    have hexp : K ≤ X := by dsimp [X]; omega
    exact (Nat.pow_le_pow_right (by decide) hexp).trans (by omega))
  have hsize' : p.size ≤ D*(2*K+1)*p.size.size := by
    have hks : k ≤ p.size.size := Nat.size_le_size (by omega)
    refine hsize.trans ?_
    gcongr
    omega
  refine ⟨p,hp,by omega,hsize,hsize',?_⟩
  intro t hte hta
  have htab : |t| ≤ 2*(K : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hta
  obtain ⟨s,hs⟩ := hte
  have hsK : 0 ≤ s + (K : ℤ) := by
    have hh := (abs_le.mp htab).1
    omega
  let i : Fin (2*K+1) := ⟨(s+K).toNat, by
    have hh := (abs_le.mp htab).2
    have hh' := Int.toNat_of_nonneg hsK
    omega⟩
  have hi : (i.val : ℤ) = s + (K : ℤ) := Int.toNat_of_nonneg hsK
  have hpcalc : (100 * (K+1)^4 : ℕ) < p := by omega
  constructor
  · have htp := Int.natAbs_le_iff_sq_le.mp (show t.natAbs ≤ (2*(K : ℤ)).natAbs by
      rw [Int.natAbs_mul]; simpa using hta)
    have hp' : ((100 * (K+1)^4 : ℕ) : ℤ) < p := by exact_mod_cast hpcalc
    push_cast at hp'
    have hK2 : (K : ℤ)^2 ≤ ((K : ℤ)+1)^4 := by
      calc
        _ ≤ ((K : ℤ)+1)^2 := pow_le_pow_left₀ (by positivity) (by omega) 2
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
    linarith only [htp,hK2,hp']
  have hi' : (r i : ℤ) = (q i : ℤ) + t - 1 := by
    have hqi := (hq i).2.1
    dsimp [r]
    rw [Int.ofNat_sub (by omega)]
    push_cast
    omega
  have hdivMi : q i ∣ M := (hdivQ i).trans (dvd_mul_left Q0 P)
  have hpqi : p ≡ r i [MOD q i] := (hpM.of_dvd hdivMi).trans (haq i)
  obtain ⟨v,hv⟩ := (hpqi.symm.dvd : (q i : ℤ) ∣ (p : ℤ)-(r i : ℤ))
  have heq : (p : ℤ)+1-t = (q i : ℤ)*(v+1) := by rw [hi'] at hv; linear_combination hv
  have hqo : (q i : ℤ) % 2 = 1 := by exact_mod_cast odd_q i
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  have hup : (p : ℤ) = 2*(u : ℤ)+1 := by exact_mod_cast hu
  have hmod := congrArg (fun z : ℤ => z % 2) heq
  rw [Int.mul_emod,hqo,one_mul,Int.emod_emod] at hmod
  have hhalf : v+1 = 2*((v+1)/2) := by omega
  have hpBig : 2*q i+2*K < p := by
    have hqK : K ≤ 2^(F*k) := by
      have hkF : k ≤ F*k := by
        simpa using Nat.mul_le_mul_right k (show 1 ≤ F by dsimp [F]; omega)
      exact (by omega : K ≤ 2^k).trans (Nat.pow_le_pow_right (by decide) hkF)
    have hpow : 4*2^(F*k) ≤ Y := by
      rw [show 4*2^(F*k) = 2^(F*k+2) by rw [pow_add, Nat.mul_comm]; rfl]
      change 2^(F*k+2) ≤ 2^X
      apply Nat.pow_le_pow_right (by decide)
      dsimp only [X]
      rw [Nat.add_mul F 8 k]
      omega
    have hqi := hqexp i
    omega
  have hhalf' : 1 < (v+1)/2 := by
    have hpBig' : 2*(q i : ℤ)+2*(K:ℤ) < p := by exact_mod_cast hpBig
    have hq' : 0 < (q i : ℤ) := by exact_mod_cast (hq i).1.pos
    by_contra! hh
    have hv2 : v+1 ≤ 2 := by omega
    have hm := mul_le_mul_of_nonneg_left hv2 hq'.le
    have ht' := (abs_le.mp htab).2
    linarith only [hpBig', hm, ht', heq]
  refine ⟨q i,((v+1)/2).toNat,by have := (hq i).2.1; omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  calc
    _ = (q i : ℤ) * (v+1) := heq
    _ = _ := by
      conv_lhs => rw [hhalf]
      ring
