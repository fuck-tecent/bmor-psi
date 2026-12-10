import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried11

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace OuterKronecker
open Finset Words ShiftPack Center AtomTuples BinTransfer CoarseShort BaseSieve BitCore ScalarGuard

noncomputable def za8 {q s ka kb La Lb Lc:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ} {res xs ys:List ℕ}
    (hq:0 < q)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hvu:Qb q res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    {idx:ℕ} (zE:idx < res.length) :
    (∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = res.getD idx 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) %
      2^(Lc*zV s) =
    word (2^zV s) Lc (zi q B (Vl idxA idxB) (res.getD idx 0)):=by
  have hrew:(∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
      if (res.getD ZW 0*res.getD Zr 0) % q = res.getD idx 0 then xs.getD ZW 0*ys.getD Zr 0 else 0) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD idx 0 then
          word (2^zV s) La (zi q B idxA (res.getD ZW 0)) *
          word (2^zV s) Lb (zi q B idxB (res.getD Zr 0))
        else 0:=by
    refine Finset.sum_congr rfl fun ZW h1 =>Finset.sum_congr rfl fun Zr h2 =>?_
    split_ifs
    · rw [hx.2 ZW (Finset.mem_range.mp h1),hy.2 Zr (Finset.mem_range.mp h2)]
    · rfl
  rw [hrew]
  have hcp:=(YZ hvu).2.1 idx zE
  exact zk6 hq hLa hLb KV hvu hcp.1 hcp.2
noncomputable def KJ {st M N k:ℕ} {xs:List ℕ}
    (hM:M ≤ 256) (hN:N ≤ 256) (FK:(k+1)*(M*N) ≤ xs.length) :
    Yi st M N ((xs.drop (k*(M*N))).take (M*N)) =
      Vj st M N (fun i j =>xs.getD (k*(M*N)+(i*N+j)) 0):=by
  have htl:((xs.drop (k*(M*N))).take (M*N)).length = M*N:=by
    rw [List.length_take_of_le (by rw [List.length_drop]; rw [Nat.add_mul,Nat.one_mul] at FK; omega)]
  rw [zdY st M N _ hM hN (by omega)]
  unfold Vj
  refine zT fun i hi =>zT fun j hj =>?_
  have hij:i*N+j < M*N:=JH hi hj
  simp only [List.getD,List.getElem?_take_of_lt hij,List.getElem?_drop]
noncomputable def FV {st M N k:ℕ} {xs:List ℕ}
    (hM:M ≤ 256) (hN:N ≤ 256) (FK:(k+1)*(M*N) ≤ xs.length) :
    Yi st M N (xs.drop (k*(M*N))) =
      Vj st M N (fun i j =>xs.getD (k*(M*N)+(i*N+j)) 0):=by
  rw [zdY st M N _ hM hN (by rw [List.length_drop]; rw [Nat.add_mul,Nat.one_mul] at FK; omega)]
  unfold Vj
  refine zT fun i hi =>zT fun j hj =>?_
  simp only [List.getD,List.getElem?_drop]
noncomputable def ziA (l0 l1:List ℕ) (n:ℕ) (h0:l0.length = n) (idx:ℕ) :
    (l0 ++ l1).getD idx 0 = if idx < n then l0.getD idx 0 else l1.getD (idx - n) 0:=by
  simp only [List.getD]
  by_cases c:idx < n
  · rw [if_pos c,List.getElem?_append_left (by omega)]
  · rw [if_neg c,List.getElem?_append_right (by omega),h0]
set_option maxHeartbeats 800000 in
noncomputable def zuc {q s ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hq:0 < q)
    (hM:1 ≤ M) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256) (hMN:2*M*N < 2^zV s)
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hS:La+Lb+1 ≤ S) (Vv:Lc ≤ S)
    (hsq:isSq = true → ys = xs)
    (hv:JA q (2*M) N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys) :
    zS q s (Vl idxA idxB) Lc res (Vz (zV s) M N S Lc isSq xs ys):=by
  unfold JA at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨⟨hvu,hlen⟩,hg1⟩,hg2⟩,htab⟩:=hv
  have hres_len:res.length = 2*M*N:=Nat.eq_of_beq_eq_true hlen
  have hg1':g1^(2*M) % q = 1 % q:=Nat.eq_of_beq_eq_true hg1
  have hg2':g2^N % q = 1 % q:=Nat.eq_of_beq_eq_true hg2
  have hres_eq:∀ b < 2,∀ i < M,∀ j < N,
      res.getD (b*(M*N)+(i*N+j)) 0 = (g1^(b*M+i)*g2^j) % q:=by
    intro b hb i hi j hj
    have zE:b*(M*N)+(i*N+j) = (b*M+i)*N+j:=by ring
    rw [zE]; exact Nat.eq_of_beq_eq_true (htab (b*M+i) (by nlinarith) j hj)
  have hnd:=(YZ hvu).1
  have hmul_iff:∀ b1 < 2,∀ i1 < M,∀ j1 < N,∀ b2 < 2,∀ i2 < M,∀ j2 < N,∀ b < 2,∀ i < M,∀ j < N,
      (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD (b2*(M*N)+(i2*N+j2)) 0) % q =
        res.getD (b*(M*N)+(i*N+j)) 0 ↔
      (b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j:=by
    intro b1 hb1 i1 hi1 j1 hj1 b2 hb2 i2 hi2 j2 hj2 b hb i hi j hj
    rw [hres_eq b1 hb1 i1 hi1 j1 hj1,hres_eq b2 hb2 i2 hi2 j2 hj2]
    set oi:=(b1*M+i1+(b2*M+i2)) % (2*M)
    set ij:=(j1+j2) % N
    have hmod_eq:((g1^(b1*M+i1)*g2^j1) % q*((g1^(b2*M+i2)*g2^j2) % q)) % q =
        res.getD (oi*N+ij) 0:=by
      rw [← Nat.mul_mod,show g1^(b1*M+i1)*g2^j1*(g1^(b2*M+i2)*g2^j2) =
          g1^(b1*M+i1+(b2*M+i2))*g2^(j1+j2) by rw [pow_add,pow_add]; ring]
      rw [Nat.mul_mod,UL hg1',UL hg2',← Nat.mul_mod]
      exact (Nat.eq_of_beq_eq_true (htab oi (Nat.mod_lt _ (by omega)) ij (Nat.mod_lt _ (by omega)))).symm
    rw [hmod_eq,show b*(M*N)+(i*N+j) = (b*M+i)*N+j by ring]
    have hlt1:oi*N+ij < res.length:=by
      rw [hres_len]; exact JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hbM:b*M+i < 2*M:=by
      rcases (by omega:b = 0 ∨ b = 1) with rfl | rfl <;> omega
    have hlt2:(b*M+i)*N+j < res.length:=by
      rw [hres_len]; exact JH hbM hj
    simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
      List.Nodup.getElem_inj_iff hnd]
    exact ⟨Fh (Nat.mod_lt _ (by omega)) hj,fun ⟨h1,h2⟩ =>by rw [h1,h2]⟩
  set W:=zV s; set st:=S*W
  have KE:0 < W:=by unfold W zV; split_ifs <;> decide
  have hst:0 < st:=Nat.mul_pos (by omega) KE
  let A:ℕ → ℕ → ℕ → ℕ:=fun b i j =>xs.getD (b*(M*N)+(i*N+j)) 0
  let B:ℕ → ℕ → ℕ → ℕ:=fun b i j =>ys.getD (b*(M*N)+(i*N+j)) 0
  let S01:ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0) (B 0) r c+Z6 M N (A 1) (B 1) r c
  let CR :ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0) (B 1) r c+Z6 M N (A 1) (B 0) r c
  let U0 :ℕ → ℕ → ℕ:=fun i c =>S01 i c+CR (M+i) c
  let U1 :ℕ → ℕ → ℕ:=fun i c =>S01 (M+i) c+CR i c
  have hfold_eq:∀ b < 2,∀ i < M,∀ j < N,
      (if b = 0 then U0 i j+(if j < N - 1 then U0 i (N+j) else 0)
       else U1 i j+(if j < N - 1 then U1 i (N+j) else 0)) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0 then
          xs.getD ZW 0*ys.getD Zr 0
        else 0:=by
    intro b hb i hi j hj
    have hsplit2:∀ (f:ℕ → ℕ),∑ idx ∈ range (2*M*N),f idx =
        ∑ b' ∈ range 2,∑ i' ∈ range M,∑ j' ∈ range N,f (b'*(M*N)+(i'*N+j')):=by
      intro f
      rw [show 2*M*N = 2*(M*N) by ring,Ut]
      refine Finset.sum_congr rfl fun b' _ =>Ut M N _
    rw [hres_len,hsplit2]
    have hrhs:(∑ b1 ∈ range 2,∑ i1 ∈ range M,∑ j1 ∈ range N,
        ∑ Zr ∈ range (2*M*N),
          if (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0
          then xs.getD (b1*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          ∑ b1 ∈ range 2,∑ b2 ∈ range 2,
            if (b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j
            then A b1 i1 j1*B b2 i2 j2 else 0:=by
      have hinner:∀ b1 ∈ range 2,∀ i1 ∈ range M,∀ j1 ∈ range N,
          (∑ Zr ∈ range (2*M*N),
            if (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0
            then xs.getD (b1*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
          ∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
            if (b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j
            then A b1 i1 j1*B b2 i2 j2 else 0:=by
        intro b1 hb1 i1 hi1 j1 hj1
        rw [hsplit2]
        refine Finset.sum_congr rfl fun b2 hb2 =>Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
        have h:=hmul_iff b1 (Finset.mem_range.mp hb1) i1 (Finset.mem_range.mp hi1) j1 (Finset.mem_range.mp hj1)
          b2 (Finset.mem_range.mp hb2) i2 (Finset.mem_range.mp hi2) j2 (Finset.mem_range.mp hj2) b hb i hi j hj
        by_cases hc:(b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j
        · rw [if_pos (h.mpr hc),if_pos hc]
        · rw [if_neg (fun h' =>hc (h.mp h')),if_neg hc]
      rw [Finset.sum_congr rfl fun b1 hb1 =>Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>hinner b1 hb1 i1 hi1 j1 hj1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ =>?_
      have hswap:∀ b1,(∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
          if (b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j then A b1 i1 j1*B b2 i2 j2 else 0) =
          ∑ i2 ∈ range M,∑ j2 ∈ range N,∑ b2 ∈ range 2,
            if (b1*M+i1+(b2*M+i2)) % (2*M) = b*M+i ∧ (j1+j2) % N = j then A b1 i1 j1*B b2 i2 j2 else 0:=by
        intro b1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
    rw [hrhs]
    dsimp only [U0,U1,S01,CR]
    simp_rw [zcc]
    have hif_sum:∀ (f:ℕ → ℕ → ℕ → ℕ → ℕ),
        (if j < N - 1 then ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,f i1 j1 i2 j2 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,if j < N - 1 then f i1 j1 i2 j2 else 0:=by
      intro f; split_ifs with h <;> simp
    by_cases hb0:b = 0
    · subst hb0
      simp only [↓reduceIte]
      simp_rw [← Finset.sum_add_distrib,hif_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      have hmi:=VE (by omega:0 < M) (by omega:i1+i2 < 2*M)
      have hmj:=VE (by omega:0 < N) (by omega:j1+j2 < 2*N)
      have hmod0:(i1+i2) % (2*M) = i1+i2:=Nat.mod_eq_of_lt (by omega)
      have hmod1:(i1+(M+i2)) % (2*M) = if i1+i2 < M then M+(i1+i2) else i1+i2 - M:=by
        split_ifs with h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
      have hmod2:(M+i1+i2) % (2*M) = if i1+i2 < M then M+(i1+i2) else i1+i2 - M:=by
        rw [show M+i1+i2 = i1+(M+i2) by omega]; exact hmod1
      have hmod3:(M+i1+(M+i2)) % (2*M) = i1+i2:=by
        rw [show M+i1+(M+i2) = (i1+i2)+2*M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hmod0,hmod1,hmod2,hmod3]
      have hM0:M ≠ 0:=by omega
      have hN0:N ≠ 0:=by omega
      have hne_iMi:i ≠ M+i:=by omega
      have hne_Mii:M+i ≠ i:=by omega
      have hne_jNj:j ≠ N+j:=by omega
      have hne_Njj:N+j ≠ j:=by omega
      rcases hmi with ⟨hlti,_⟩ | ⟨hgei,_⟩ <;> rcases hmj with ⟨hltj,hqj⟩ | ⟨hgej,hqj⟩
      · rw [hqj,if_pos hlti]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:M+(i1+i2) ≠ i:=by omega
        have h3:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = j <;>
          simp [ci,cj,h1,h2,h3,hM0,hN0]
      · rw [hqj,if_pos hlti]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:M+(i1+i2) ≠ i:=by omega
        have h3:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,h3,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,h3,hM0,hN0,show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,h3,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,h3,hM0,hN0,show j1+j2 - N ≠ j by omega]
      · rw [hqj,if_neg (by omega:¬ i1+i2 < M)]
        have h1:i1+i2 ≠ i:=by omega
        have h3:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = j
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M = i by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M = i by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M ≠ i by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M ≠ i by omega]
      · rw [hqj,if_neg (by omega:¬ i1+i2 < M)]
        have h1:i1+i2 ≠ i:=by omega
        have h3:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h3,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N ≠ j by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N ≠ j by omega]
    · have hb1:b = 1:=by omega
      subst hb1
      simp only [Nat.one_ne_zero,↓reduceIte]
      simp_rw [← Finset.sum_add_distrib,hif_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      have hmi:=VE (by omega:0 < M) (by omega:i1+i2 < 2*M)
      have hmj:=VE (by omega:0 < N) (by omega:j1+j2 < 2*N)
      have hmod0:(i1+i2) % (2*M) = i1+i2:=Nat.mod_eq_of_lt (by omega)
      have hmod1:(i1+(M+i2)) % (2*M) = if i1+i2 < M then M+(i1+i2) else i1+i2 - M:=by
        split_ifs with h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
      have hmod2:(M+i1+i2) % (2*M) = if i1+i2 < M then M+(i1+i2) else i1+i2 - M:=by
        rw [show M+i1+i2 = i1+(M+i2) by omega]; exact hmod1
      have hmod3:(M+i1+(M+i2)) % (2*M) = i1+i2:=by
        rw [show M+i1+(M+i2) = (i1+i2)+2*M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [hmod0,hmod1,hmod2,hmod3]
      have hM0:M ≠ 0:=by omega
      have hN0:N ≠ 0:=by omega
      rcases hmi with ⟨hlti,_⟩ | ⟨hgei,_⟩ <;> rcases hmj with ⟨hltj,hqj⟩ | ⟨hgej,hqj⟩
      · rw [hqj,if_pos hlti]
        have h1:i1+i2 ≠ M+i:=by omega
        have h3:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = j
        · simp [ci,cj,h1,h3,hM0,hN0]
        · simp [ci,cj,h1,h3,hM0,hN0]
        · simp [ci,cj,h1,h3,hM0,hN0,show M+(i1+i2) ≠ M+i by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show M+(i1+i2) ≠ M+i by omega]
      · rw [hqj,if_pos hlti]
        have h1:i1+i2 ≠ M+i:=by omega
        have h3:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h3,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h3,hM0,hN0,show M+(i1+i2) ≠ M+i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h3,hM0,hN0,show M+(i1+i2) ≠ M+i by omega,show j1+j2 - N ≠ j by omega]
      · rw [hqj,if_neg (by omega:¬ i1+i2 < M)]
        have h1:i1+i2 ≠ i:=by omega
        have h2:i1+i2 - M ≠ M+i:=by omega
        have h3:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = j <;>
          simp [ci,cj,h1,h2,h3,hM0,hN0]
      · rw [hqj,if_neg (by omega:¬ i1+i2 < M)]
        have h1:i1+i2 ≠ i:=by omega
        have h2:i1+i2 - M ≠ M+i:=by omega
        have h3:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,h3,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,h3,hM0,hN0,show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,h3,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,h3,hM0,hN0,show j1+j2 - N ≠ j by omega]
  have hfull_lt:∀ b < 2,∀ i < M,∀ j < N,
      (if b = 0 then U0 i j+(if j < N - 1 then U0 i (N+j) else 0)
       else U1 i j+(if j < N - 1 then U1 i (N+j) else 0)) < 2^st:=by
    intro b hb i hi j hj
    rw [hfold_eq b hb i hi j hj]
    exact zef KT KU hS (by rw [hres_len]; exact hMN) hvu hx hy _
  have zdA:∀ i < M,∀ c < 2*N - 1,U0 i c < 2^st:=fun i hi c hc =>by
    have h:=hfull_lt 0 (by decide) i hi (c % N) (Nat.mod_lt _ (by omega))
    simp only [↓reduceIte] at h
    rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨_,hq'⟩ | ⟨_,hq'⟩
    · rw [hq'] at h; omega
    · rw [hq',if_pos (by omega),show N+(c - N) = c by omega] at h; omega
  have zdB:∀ i < M,∀ c < 2*N - 1,U1 i c < 2^st:=fun i hi c hc =>by
    have h:=hfull_lt 1 (by decide) i hi (c % N) (Nat.mod_lt _ (by omega))
    simp only [Nat.one_ne_zero,↓reduceIte] at h
    rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨_,hq'⟩ | ⟨_,hq'⟩
    · rw [hq'] at h; omega
    · rw [hq',if_pos (by omega),show N+(c - N) = c by omega] at h; omega
  have zpD:∀ r < 2*M,∀ c < 2*N - 1,S01 r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=zdA r h1 c hc; dsimp only [U0] at this; omega
    · have:=zdB (r - M) (by omega) c hc; dsimp only [U1] at this; rw [show M+(r - M) = r by omega] at this; omega
  have zo5:∀ r < 2*M,∀ c < 2*N - 1,CR r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=zdB r h1 c hc; dsimp only [U1] at this; omega
    · have:=zdA (r - M) (by omega) c hc; dsimp only [U0] at this; rw [show M+(r - M) = r by omega] at this; omega
  unfold Vz
  have hst_eq:Nat.mul S W = st:=rfl
  have I7:Nat.mul Lc W = Lc*W:=rfl
  have Ei:Nat.mul M N = M*N:=rfl
  simp only [bindN_eq,Kg,E1,hst_eq,I7,Ei]
  have hA0:Yi st M N (xs.take (M*N)) = Vj st M N (A 0):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hx.1,hres_len,Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
  have hA1:Yi st M N (xs.drop (M*N)) = Vj st M N (A 1):=by
    simpa [A] using FV (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (le_of_eq (by rw [hx.1,hres_len]; ring))
  have hB0:(if isSq then Yi st M N (xs.take (M*N)) else Yi st M N (ys.take (M*N))) = Vj st M N (B 0):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hy.1,hres_len,Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 = A 0 from by funext i j; simp [A,B,hyx]]; exact hA0
  have hB1:(if isSq then Yi st M N (xs.drop (M*N)) else Yi st M N (ys.drop (M*N))) = Vj st M N (B 1):=by
    cases isSq
    · simpa [B] using FV (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (le_of_eq (by rw [hy.1,hres_len]; ring))
    · have hyx:=hsq rfl; rw [show B 1 = A 1 from by funext i j; simp [A,B,hyx]]; exact hA1
  rw [hB0,hB1,hA0,hA1,
    zj8 _ _ _ _ isSq (fun h =>by have hyx:=hsq h; exact ⟨by simp [A,B,hyx],by simp [A,B,hyx]⟩)]
  simp only [zbf st M N hN,zd0]
  have ⟨hs_lo,hs_hi⟩:=UK S01 zpD
  have ⟨hc_lo,hc_hi⟩:=UK CR zo5
  rw [hs_lo,hs_hi,hc_lo,hc_hi,Zg,Zg,Uv,Uv,
    zcb hM hN (Nat.mul_le_mul_right W Vv),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM U0 U0
      (fun i hi c hc =>⟨zdA i hi c hc,zdA i hi c hc⟩) (fun i hi j hj =>by simpa using hfull_lt 0 (by decide) i hi j hj),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM U1 U1
      (fun i hi c hc =>⟨zdB i hi c hc,zdB i hi c hc⟩) (fun i hi j hj =>by simpa using hfull_lt 1 (by decide) i hi j hj)]
  refine ⟨by simp [hres_len]; ring,fun idx zE =>?_⟩
  rw [ziA _ _ (M*N) (by simp) idx]
  by_cases hlo:idx < M*N
  · rw [if_pos hlo]
    have hdivM:idx/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hlo
    have hmodN:idx % N < N:=Nat.mod_lt idx (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range hlo,Option.map_some,Option.getD_some]
    have h0:=hfold_eq 0 (by decide) (idx/N) hdivM (idx % N) hmodN
    simp only [↓reduceIte,Nat.zero_mul,Nat.zero_add,show idx/N*N+idx % N = idx by rw [Nat.mul_comm,Nat.div_add_mod]] at h0
    rw [h0]; exact za8 hq hLa hLb KV hvu hx hy zE
  · rw [if_neg hlo]
    have hhi:idx - M*N < M*N:=by rw [hres_len,Nat.mul_assoc] at zE; omega
    have hdivM:(idx - M*N)/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
    have hmodN:(idx - M*N) % N < N:=Nat.mod_lt _ (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range hhi,Option.map_some,Option.getD_some]
    have h1:=hfold_eq 1 (by decide) ((idx - M*N)/N) hdivM ((idx - M*N) % N) hmodN
    simp only [Nat.one_ne_zero,↓reduceIte,Nat.one_mul,
      show (idx - M*N)/N*N+(idx - M*N) % N = idx - M*N by rw [Nat.mul_comm,Nat.div_add_mod],
      show M*N+(idx - M*N) = idx by omega] at h1
    rw [h1]; exact za8 hq hLa hLb KV hvu hx hy zE
set_option maxHeartbeats 800000 in
noncomputable def zue {q s ka kb La Lb Lc M N S h g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hq:0 < q)
    (hM:1 ≤ M) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256) (hMN:2*M*N < 2^zV s)
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hS:La+Lb+1 ≤ S) (Vv:Lc ≤ S)
    (hsq:isSq = true → ys = xs)
    (hv:Ku q M N h g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys) :
    zS q s (Vl idxA idxB) Lc res (ZZ (zV s) M N S Lc isSq xs ys):=by
  unfold Ku at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨⟨⟨hvu,hlen⟩,hh⟩,hg1⟩,hg2⟩,htab⟩:=hv
  have hres_len:res.length = 2*(M*N):=Nat.eq_of_beq_eq_true hlen
  have hh':h^2 % q = 1 % q:=Nat.eq_of_beq_eq_true hh
  have hg1':g1^M % q = 1 % q:=Nat.eq_of_beq_eq_true hg1
  have hg2':g2^N % q = 1 % q:=Nat.eq_of_beq_eq_true hg2
  have hres_eq:∀ b < 2,∀ i < M,∀ j < N,
      res.getD (b*(M*N)+(i*N+j)) 0 = (h^b*(g1^i*g2^j)) % q :=
    fun b hb i hi j hj =>Nat.eq_of_beq_eq_true (htab b hb i hi j hj)
  have hnd:=(YZ hvu).1
  have hmul_iff:∀ b1 < 2,∀ i1 < M,∀ j1 < N,∀ b2 < 2,∀ i2 < M,∀ j2 < N,∀ b < 2,∀ i < M,∀ j < N,
      (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD (b2*(M*N)+(i2*N+j2)) 0) % q =
        res.getD (b*(M*N)+(i*N+j)) 0 ↔
      (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j:=by
    intro b1 hb1 i1 hi1 j1 hj1 b2 hb2 i2 hi2 j2 hj2 b hb i hi j hj
    rw [hres_eq b1 hb1 i1 hi1 j1 hj1,hres_eq b2 hb2 i2 hi2 j2 hj2]
    set ob:=(b1+b2) % 2; set oi:=(i1+i2) % M; set ij:=(j1+j2) % N
    have hmod_eq:((h^b1*(g1^i1*g2^j1)) % q*((h^b2*(g1^i2*g2^j2)) % q)) % q =
        res.getD (ob*(M*N)+(oi*N+ij)) 0:=by
      rw [← Nat.mul_mod,show h^b1*(g1^i1*g2^j1)*(h^b2*(g1^i2*g2^j2)) =
          h^(b1+b2)*(g1^(i1+i2)*g2^(j1+j2)) by rw [pow_add,pow_add,pow_add]; ring]
      rw [Nat.mul_mod,UL hh',Nat.mul_mod (g1^_),
        UL hg1',UL hg2',
        ← Nat.mul_mod (g1^_),← Nat.mul_mod]
      exact (hres_eq ob (Nat.mod_lt _ (by decide)) oi (Nat.mod_lt _ (by omega)) ij (Nat.mod_lt _ (by omega))).symm
    rw [hmod_eq]
    have hlt_r1:oi*N+ij < M*N:=JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hlt_r2:i*N+j < M*N:=JH hi hj
    have hlt1:ob*(M*N)+(oi*N+ij) < res.length:=by
      rw [hres_len]; exact JH (Nat.mod_lt _ (by decide)) hlt_r1
    have hlt2:b*(M*N)+(i*N+j) < res.length:=by
      rw [hres_len]; exact JH hb hlt_r2
    simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
      List.Nodup.getElem_inj_iff hnd]
    constructor
    · intro heq
      obtain ⟨h1,h2⟩:=Fh hlt_r1 hlt_r2 heq
      obtain ⟨h3,h4⟩:=Fh (Nat.mod_lt _ (by omega)) hj h2
      exact ⟨h1,h3,h4⟩
    · intro ⟨h1,h2,h3⟩; rw [h1,h2,h3]
  set W:=zV s; set st:=S*W
  have KE:0 < W:=by unfold W zV; split_ifs <;> decide
  have hst:0 < st:=Nat.mul_pos (by omega) KE
  let A:ℕ → ℕ → ℕ → ℕ:=fun b i j =>xs.getD (b*(M*N)+(i*N+j)) 0
  let B:ℕ → ℕ → ℕ → ℕ:=fun b i j =>ys.getD (b*(M*N)+(i*N+j)) 0
  let F:ℕ → ℕ → ℕ → ℕ:=fun b r c =>
    if b = 0 then Z6 M N (A 0) (B 0) r c+Z6 M N (A 1) (B 1) r c
    else Z6 M N (A 0) (B 1) r c+Z6 M N (A 1) (B 0) r c
  let U:ℕ → ℕ → ℕ → ℕ:=fun b i c =>F b i c+F b (M+i) c
  have hfold_eq:∀ b < 2,∀ i < M,∀ j < N,
      U b i j+(if j < N - 1 then U b i (N+j) else 0) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0 then
          xs.getD ZW 0*ys.getD Zr 0
        else 0:=by
    intro b hb i hi j hj
    have hsplit2:∀ (f:ℕ → ℕ),∑ idx ∈ range (2*(M*N)),f idx =
        ∑ b' ∈ range 2,∑ i' ∈ range M,∑ j' ∈ range N,f (b'*(M*N)+(i'*N+j')):=by
      intro f; rw [Ut]; refine Finset.sum_congr rfl fun b' _ =>Ut M N _
    rw [hres_len,hsplit2]
    have hrhs:(∑ b1 ∈ range 2,∑ i1 ∈ range M,∑ j1 ∈ range N,
        ∑ Zr ∈ range (2*(M*N)),
          if (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0
          then xs.getD (b1*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          ∑ b1 ∈ range 2,∑ b2 ∈ range 2,
            if (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
            then A b1 i1 j1*B b2 i2 j2 else 0:=by
      have hinner:∀ b1 ∈ range 2,∀ i1 ∈ range M,∀ j1 ∈ range N,
          (∑ Zr ∈ range (2*(M*N)),
            if (res.getD (b1*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD (b*(M*N)+(i*N+j)) 0
            then xs.getD (b1*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
          ∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
            if (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
            then A b1 i1 j1*B b2 i2 j2 else 0:=by
        intro b1 hb1 i1 hi1 j1 hj1; rw [hsplit2]
        refine Finset.sum_congr rfl fun b2 hb2 =>Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
        have h:=hmul_iff b1 (Finset.mem_range.mp hb1) i1 (Finset.mem_range.mp hi1) j1 (Finset.mem_range.mp hj1)
          b2 (Finset.mem_range.mp hb2) i2 (Finset.mem_range.mp hi2) j2 (Finset.mem_range.mp hj2) b hb i hi j hj
        by_cases hc:(b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
        · rw [if_pos (h.mpr hc),if_pos hc]
        · rw [if_neg (fun h' =>hc (h.mp h')),if_neg hc]
      rw [Finset.sum_congr rfl fun b1 hb1 =>Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>hinner b1 hb1 i1 hi1 j1 hj1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ =>?_
      have hswap:∀ b1,(∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
          if (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j then A b1 i1 j1*B b2 i2 j2 else 0) =
          ∑ i2 ∈ range M,∑ j2 ∈ range N,∑ b2 ∈ range 2,
            if (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j then A b1 i1 j1*B b2 i2 j2 else 0:=by
        intro b1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
    rw [hrhs]
    dsimp only [U,F]
    have hif_sum:∀ (f:ℕ → ℕ → ℕ → ℕ → ℕ),
        (if j < N - 1 then ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,f i1 j1 i2 j2 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,if j < N - 1 then f i1 j1 i2 j2 else 0:=by
      intro f; split_ifs with h <;> simp
    have hb_cases:b = 0 ∨ b = 1:=by omega
    rcases hb_cases with rfl | rfl <;>
    · simp only [↓reduceIte,Nat.one_ne_zero]
      simp_rw [zcc,← Finset.sum_add_distrib,hif_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
      have hmi:=VE (by omega:0 < M) (by omega:i1+i2 < 2*M)
      have hmj:=VE (by omega:0 < N) (by omega:j1+j2 < 2*N)
      have hM0:M ≠ 0:=by omega
      have hN0:N ≠ 0:=by omega
      rcases hmi with ⟨hlti,hqi⟩ | ⟨hgei,hqi⟩ <;> rcases hmj with ⟨hltj,hqj⟩ | ⟨hgej,hqj⟩
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = j <;>
          (simp [ci,cj,h1,h2,hM0,hN0]; try ring)
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show j1+j2 - N ≠ j by omega]
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ i:=by omega
        have h2:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = j
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega]
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ i:=by omega
        have h2:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N ≠ j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N ≠ j by omega]
  have hfull_lt:∀ b < 2,∀ i < M,∀ j < N,
      U b i j+(if j < N - 1 then U b i (N+j) else 0) < 2^st:=by
    intro b hb i hi j hj
    rw [hfold_eq b hb i hi j hj]
    exact zef KT KU hS (by rw [hres_len]; linarith) hvu hx hy _
  have Kj:∀ b < 2,∀ i < M,∀ c < 2*N - 1,U b i c < 2^st:=fun b hb i hi c hc =>by
    have h:=hfull_lt b hb i hi (c % N) (Nat.mod_lt _ (by omega))
    rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨_,hq'⟩ | ⟨_,hq'⟩
    · rw [hq'] at h; omega
    · rw [hq',if_pos (by omega),show N+(c - N) = c by omega] at h; omega
  have Iw:∀ b < 2,∀ r < 2*M,∀ c < 2*N - 1,F b r c < 2^st:=fun b hb r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=Kj b hb r h1 c hc; dsimp only [U] at this; omega
    · have:=Kj b hb (r - M) (by omega) c hc; dsimp only [U] at this; rw [show M+(r - M) = r by omega] at this; omega
  unfold ZZ Iv
  have hst_eq:Nat.mul S W = st:=rfl
  have I7:Nat.mul Lc W = Lc*W:=rfl
  have Ei:Nat.mul M N = M*N:=rfl
  simp only [bindN_eq,Kg,E1,hst_eq,I7,Ei]
  have hA0:Yi st M N (xs.take (M*N)) = Vj st M N (A 0):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have hA1:Yi st M N (xs.drop (M*N)) = Vj st M N (A 1):=by
    simpa [A] using FV (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (le_of_eq (by rw [hx.1,hres_len]))
  have hB0:(if isSq then Yi st M N (xs.take (M*N)) else Yi st M N (ys.take (M*N))) = Vj st M N (B 0):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 = A 0 from by funext i j; simp [A,B,hyx]]; exact hA0
  have hB1:(if isSq then Yi st M N (xs.drop (M*N)) else Yi st M N (ys.drop (M*N))) = Vj st M N (B 1):=by
    cases isSq
    · simpa [B] using FV (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (le_of_eq (by rw [hy.1,hres_len]))
    · have hyx:=hsq rfl; rw [show B 1 = A 1 from by funext i j; simp [A,B,hyx]]; exact hA1
  rw [hB0,hB1,hA0,hA1,
    zj8 _ _ _ _ isSq (fun h =>by have hyx:=hsq h; exact ⟨by simp [A,B,hyx],by simp [A,B,hyx]⟩)]
  simp only [zbf st M N hN,zd0]
  have hF0:Vt st M N (fun r c =>Z6 M N (A 0) (B 0) r c+Z6 M N (A 1) (B 1) r c) = Vt st M N (F 0):=rfl
  have hF1:Vt st M N (fun r c =>Z6 M N (A 0) (B 1) r c+Z6 M N (A 1) (B 0) r c) = Vt st M N (F 1):=rfl
  rw [hF0,hF1]
  have ⟨h0l,h0h⟩:=UK (F 0) (Iw 0 (by decide))
  have ⟨h1l,h1h⟩:=UK (F 1) (Iw 1 (by decide))
  rw [h0l,h0h,h1l,h1h,Zg,Zg,Uv,Uv,
    zcb hM hN (Nat.mul_le_mul_right W Vv),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 0) (U 0)
      (fun i hi c hc =>⟨Kj 0 (by decide) i hi c hc,Kj 0 (by decide) i hi c hc⟩) (hfull_lt 0 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 1) (U 1)
      (fun i hi c hc =>⟨Kj 1 (by decide) i hi c hc,Kj 1 (by decide) i hi c hc⟩) (hfull_lt 1 (by decide))]
  refine ⟨by simp [hres_len]; ring,fun idx zE =>?_⟩
  rw [ziA _ _ (M*N) (by simp) idx]
  by_cases hlo:idx < M*N
  · rw [if_pos hlo]
    have hdivM:idx/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hlo
    have hmodN:idx % N < N:=Nat.mod_lt idx (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range hlo,Option.map_some,Option.getD_some]
    have h0:=hfold_eq 0 (by decide) (idx/N) hdivM (idx % N) hmodN
    simp only [Nat.zero_mul,Nat.zero_add,show idx/N*N+idx % N = idx by rw [Nat.mul_comm,Nat.div_add_mod]] at h0
    rw [h0]; exact za8 hq hLa hLb KV hvu hx hy zE
  · rw [if_neg hlo]
    have hhi:idx - M*N < M*N:=by rw [hres_len] at zE; omega
    have hdivM:(idx - M*N)/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
    have hmodN:(idx - M*N) % N < N:=Nat.mod_lt _ (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range hhi,Option.map_some,Option.getD_some]
    have h1:=hfold_eq 1 (by decide) ((idx - M*N)/N) hdivM ((idx - M*N) % N) hmodN
    simp only [Nat.one_mul,
      show (idx - M*N)/N*N+(idx - M*N) % N = idx - M*N by rw [Nat.mul_comm,Nat.div_add_mod],
      show M*N+(idx - M*N) = idx by omega] at h1
    rw [h1]; exact za8 hq hLa hLb KV hvu hx hy zE
noncomputable def ziB (l0 l1 l2 l3:List ℕ) (n:ℕ)
    (h0:l0.length = n) (h1:l1.length = n) (h2:l2.length = n) (idx:ℕ) :
    (l0 ++ l1 ++ l2 ++ l3).getD idx 0 =
      if idx < n then l0.getD idx 0
      else if idx < 2*n then l1.getD (idx - n) 0
      else if idx < 3*n then l2.getD (idx - 2*n) 0
      else l3.getD (idx - 3*n) 0:=by
  have h01:(l0 ++ l1).length = 2*n:=by rw [List.length_append,h0,h1]; omega
  have h012:(l0 ++ l1 ++ l2).length = 3*n:=by rw [List.length_append,h01,h2]; omega
  simp only [List.getD]
  by_cases c1:idx < n
  · rw [if_pos c1,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · rw [if_neg c1]
    by_cases c2:idx < 2*n
    · rw [if_pos c2,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),h0]
    · rw [if_neg c2]
      by_cases c3:idx < 3*n
      · rw [if_pos c3,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),h01]
      · rw [if_neg c3,List.getElem?_append_right (by omega),h012]
set_option maxHeartbeats 1200000 in
noncomputable def zuf {q s ka kb La Lb Lc M N S h1 h2 g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hq:0 < q)
    (hM:1 ≤ M) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256) (hMN:4*M*N < 2^zV s)
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hS:La+Lb+1 ≤ S) (Vv:Lc ≤ S)
    (hsq:isSq = true → ys = xs)
    (hv:EX q M N h1 h2 g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys) :
    zS q s (Vl idxA idxB) Lc res (VY (zV s) M N S Lc isSq xs ys):=by
  unfold EX at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨⟨⟨⟨hvu,hlen⟩,hh1⟩,hh2⟩,hg1⟩,hg2⟩,htab⟩:=hv
  have hres_len:res.length = 4*(M*N):=Nat.eq_of_beq_eq_true hlen
  have hh1':h1^2 % q = 1 % q:=Nat.eq_of_beq_eq_true hh1
  have hh2':h2^2 % q = 1 % q:=Nat.eq_of_beq_eq_true hh2
  have hg1':g1^M % q = 1 % q:=Nat.eq_of_beq_eq_true hg1
  have hg2':g2^N % q = 1 % q:=Nat.eq_of_beq_eq_true hg2
  have hres_eq:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 = (h1^a*(h2^b*(g1^i*g2^j))) % q :=
    fun a ha b hb i hi j hj =>Nat.eq_of_beq_eq_true (htab a ha b hb i hi j hj)
  have hnd:=(YZ hvu).1
  have hmul_iff:∀ a1 < 2,∀ b1 < 2,∀ i1 < M,∀ j1 < N,
      ∀ a2 < 2,∀ b2 < 2,∀ i2 < M,∀ j2 < N,
      ∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD ((2*a2+b2)*(M*N)+(i2*N+j2)) 0) % q =
        res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 ↔
      (a1+a2) % 2 = a ∧ (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j:=by
    intro a1 ha1 b1 hb1 i1 hi1 j1 hj1 a2 ha2 b2 hb2 i2 hi2 j2 hj2 a ha b hb i hi j hj
    rw [hres_eq a1 ha1 b1 hb1 i1 hi1 j1 hj1,hres_eq a2 ha2 b2 hb2 i2 hi2 j2 hj2]
    set oa:=(a1+a2) % 2; set ob:=(b1+b2) % 2; set oi:=(i1+i2) % M; set ij:=(j1+j2) % N
    have hmod_eq:((h1^a1*(h2^b1*(g1^i1*g2^j1))) % q *
        ((h1^a2*(h2^b2*(g1^i2*g2^j2))) % q)) % q =
        res.getD ((2*oa+ob)*(M*N)+(oi*N+ij)) 0:=by
      rw [← Nat.mul_mod,show h1^a1*(h2^b1*(g1^i1*g2^j1))*(h1^a2*(h2^b2*(g1^i2*g2^j2))) =
          h1^(a1+a2)*(h2^(b1+b2)*(g1^(i1+i2)*g2^(j1+j2))) by rw [pow_add,pow_add,pow_add,pow_add]; ring]
      rw [Nat.mul_mod,UL hh1',Nat.mul_mod (h2^_),UL hh2',
        Nat.mul_mod (g1^_),UL hg1',UL hg2',
        ← Nat.mul_mod (g1^_),← Nat.mul_mod (h2^_),← Nat.mul_mod]
      exact (hres_eq oa (Nat.mod_lt _ (by decide)) ob (Nat.mod_lt _ (by decide)) oi (Nat.mod_lt _ (by omega)) ij (Nat.mod_lt _ (by omega))).symm
    rw [hmod_eq]
    have hlt_ab1:2*oa+ob < 4:=by
      have:=Nat.mod_lt (a1+a2) (by decide:0 < 2); have:=Nat.mod_lt (b1+b2) (by decide:0 < 2); omega
    have hlt_r1:oi*N+ij < M*N:=JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hlt_r2:i*N+j < M*N:=JH hi hj
    have hlt1:(2*oa+ob)*(M*N)+(oi*N+ij) < res.length:=by
      rw [hres_len]; exact JH hlt_ab1 hlt_r1
    have hlt2:(2*a+b)*(M*N)+(i*N+j) < res.length:=by
      rw [hres_len]; exact JH (by omega) hlt_r2
    simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
      List.Nodup.getElem_inj_iff hnd]
    constructor
    · intro heq
      obtain ⟨h1,h2⟩:=Fh hlt_r1 hlt_r2 heq
      obtain ⟨h3,h4⟩:=Fh (Nat.mod_lt _ (by omega)) hj h2
      have hlt_ob:ob < 2:=Nat.mod_lt _ (by decide)
      exact ⟨by omega,by omega,h3,h4⟩
    · intro ⟨ha',hb',hi',hj'⟩; rw [ha',hb',hi',hj']
  set W:=zV s; set st:=S*W
  have KE:0 < W:=by unfold W zV; split_ifs <;> decide
  have hst:0 < st:=Nat.mul_pos (by omega) KE
  let A:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i j =>xs.getD ((2*a+b)*(M*N)+(i*N+j)) 0
  let B:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i j =>ys.getD ((2*a+b)*(M*N)+(i*N+j)) 0
  let F:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b r c =>
    match a,b with
    | 0,0 =>Z6 M N (A 0 0) (B 0 0) r c+Z6 M N (A 0 1) (B 0 1) r c +
              Z6 M N (A 1 0) (B 1 0) r c+Z6 M N (A 1 1) (B 1 1) r c
    | 0,_ =>Z6 M N (A 0 0) (B 0 1) r c+Z6 M N (A 0 1) (B 0 0) r c +
              Z6 M N (A 1 0) (B 1 1) r c+Z6 M N (A 1 1) (B 1 0) r c
    | _,0 =>Z6 M N (A 0 0) (B 1 0) r c+Z6 M N (A 0 1) (B 1 1) r c +
              Z6 M N (A 1 0) (B 0 0) r c+Z6 M N (A 1 1) (B 0 1) r c
    | _,_ =>Z6 M N (A 0 0) (B 1 1) r c+Z6 M N (A 0 1) (B 1 0) r c +
              Z6 M N (A 1 0) (B 0 1) r c+Z6 M N (A 1 1) (B 0 0) r c
  let U:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i c =>F a b i c+F a b (M+i) c
  have hfold_eq:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      U a b i j+(if j < N - 1 then U a b i (N+j) else 0) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 then
          xs.getD ZW 0*ys.getD Zr 0
        else 0:=by
    intro a ha b hb i hi j hj
    have hsplit4:∀ (f:ℕ → ℕ),∑ idx ∈ range (4*(M*N)),f idx =
        ∑ a' ∈ range 2,∑ b' ∈ range 2,∑ i' ∈ range M,∑ j' ∈ range N,f ((2*a'+b')*(M*N)+(i'*N+j')):=by
      intro f
      rw [Ut 4 (M*N),show (4:ℕ) = 2*2 by rfl,Ut 2 2]
      refine Finset.sum_congr rfl fun a' _ =>Finset.sum_congr rfl fun b' _ =>by
        rw [show a'*2+b' = 2*a'+b' by ring]; exact Ut M N _
    rw [hres_len,hsplit4]
    have hrhs:(∑ a1 ∈ range 2,∑ b1 ∈ range 2,∑ i1 ∈ range M,∑ j1 ∈ range N,
        ∑ Zr ∈ range (4*(M*N)),
          if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
          then xs.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          ∑ a1 ∈ range 2,∑ b1 ∈ range 2,∑ a2 ∈ range 2,∑ b2 ∈ range 2,
            if (a1+a2) % 2 = a ∧ (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
      have hinner:∀ a1 ∈ range 2,∀ b1 ∈ range 2,∀ i1 ∈ range M,∀ j1 ∈ range N,
          (∑ Zr ∈ range (4*(M*N)),
            if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
            then xs.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
          ∑ i2 ∈ range M,∑ j2 ∈ range N,∑ a2 ∈ range 2,∑ b2 ∈ range 2,
            if (a1+a2) % 2 = a ∧ (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
        intro a1 ha1 b1 hb1 i1 hi1 j1 hj1; rw [hsplit4]
        have hrew:(∑ a2 ∈ range 2,∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
            if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD ((2*a2+b2)*(M*N)+(i2*N+j2)) 0) % q =
              res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0) =
            ∑ a2 ∈ range 2,∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
              if (a1+a2) % 2 = a ∧ (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
              then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
          refine Finset.sum_congr rfl fun a2 ha2 =>Finset.sum_congr rfl fun b2 hb2 =>
            Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
          have h:=hmul_iff a1 (Finset.mem_range.mp ha1) b1 (Finset.mem_range.mp hb1) i1 (Finset.mem_range.mp hi1) j1 (Finset.mem_range.mp hj1)
            a2 (Finset.mem_range.mp ha2) b2 (Finset.mem_range.mp hb2) i2 (Finset.mem_range.mp hi2) j2 (Finset.mem_range.mp hj2) a ha b hb i hi j hj
          by_cases hc:(a1+a2) % 2 = a ∧ (b1+b2) % 2 = b ∧ (i1+i2) % M = i ∧ (j1+j2) % N = j
          · rw [if_pos (h.mpr hc),if_pos hc]
          · rw [if_neg (fun h' =>hc (h.mp h')),if_neg hc]
        rw [hrew]
        conv_lhs =>arg 2; ext a2; rw [Finset.sum_comm]; arg 2; ext i2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
      rw [Finset.sum_congr rfl fun a1 ha1 =>Finset.sum_congr rfl fun b1 hb1 =>Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>hinner a1 ha1 b1 hb1 i1 hi1 j1 hj1]
      conv_lhs =>arg 2; ext a1; rw [Finset.sum_comm]; arg 2; ext i1; rw [Finset.sum_comm]; arg 2; ext j1; rw [Finset.sum_comm]; arg 2; ext i2; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
    rw [hrhs]
    dsimp only [U,F]
    have hif_sum:∀ (f:ℕ → ℕ → ℕ → ℕ → ℕ),
        (if j < N - 1 then ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,f i1 j1 i2 j2 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,if j < N - 1 then f i1 j1 i2 j2 else 0:=by
      intro f; split_ifs with h <;> simp
    have ha_c:a = 0 ∨ a = 1:=by omega
    have hb_c:b = 0 ∨ b = 1:=by omega
    rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;>
    · simp only [Nat.sub_zero,Nat.sub_self]
      simp_rw [zcc,← Finset.sum_add_distrib,hif_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
      have hmi:=VE (by omega:0 < M) (by omega:i1+i2 < 2*M)
      have hmj:=VE (by omega:0 < N) (by omega:j1+j2 < 2*N)
      have hM0:M ≠ 0:=by omega
      have hN0:N ≠ 0:=by omega
      rcases hmi with ⟨hlti,hqi⟩ | ⟨hgei,hqi⟩ <;> rcases hmj with ⟨hltj,hqj⟩ | ⟨hgej,hqj⟩
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = j <;>
          (simp [ci,cj,h1,h2,hM0,hN0]; try ring)
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ M+i:=by omega
        have h2:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show j1+j2 - N ≠ j by omega]
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ i:=by omega
        have h2:j1+j2 ≠ N+j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = j
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega]
      · rw [hqi,hqj]
        have h1:i1+i2 ≠ i:=by omega
        have h2:j1+j2 ≠ j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,h1,h2,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M = i by omega,show j1+j2 - N ≠ j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,h1,h2,hM0,hN0,show i1+i2 - M ≠ i by omega,show j1+j2 - N ≠ j by omega]
  have hfull_lt:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      U a b i j+(if j < N - 1 then U a b i (N+j) else 0) < 2^st:=by
    intro a ha b hb i hi j hj
    rw [hfold_eq a ha b hb i hi j hj]
    exact zef KT KU hS (by rw [hres_len]; linarith) hvu hx hy _
  have Kj:∀ a < 2,∀ b < 2,∀ i < M,∀ c < 2*N - 1,U a b i c < 2^st:=fun a ha b hb i hi c hc =>by
    have h:=hfull_lt a ha b hb i hi (c % N) (Nat.mod_lt _ (by omega))
    rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨_,hq'⟩ | ⟨_,hq'⟩
    · rw [hq'] at h; omega
    · rw [hq',if_pos (by omega),show N+(c - N) = c by omega] at h; omega
  have Iw:∀ a < 2,∀ b < 2,∀ r < 2*M,∀ c < 2*N - 1,F a b r c < 2^st:=fun a ha b hb r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=Kj a ha b hb r h1 c hc; dsimp only [U] at this; omega
    · have:=Kj a ha b hb (r - M) (by omega) c hc; dsimp only [U] at this; rw [show M+(r - M) = r by omega] at this; omega
  unfold VY Iv
  have hst_eq:Nat.mul S W = st:=rfl
  have I7:Nat.mul Lc W = Lc*W:=rfl
  have Ei:Nat.mul M N = M*N:=rfl
  simp only [bindN_eq,zeq,E1,hst_eq,I7,Ei]
  have QV:Yi st M N (xs.take (M*N)) = Vj st M N (A 0 0):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have UY:Yi st M N ((xs.drop (M*N)).take (M*N)) = Vj st M N (A 0 1):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have UZ:Yi st M N ((xs.drop (Nat.mul 2 (M*N))).take (M*N)) = Vj st M N (A 1 0):=by
    simpa [A,Zh] using KJ (st:=st) (M:=M) (N:=N) (k:=2) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have U2:Yi st M N (xs.drop (Nat.mul 3 (M*N))) = Vj st M N (A 1 1):=by
    simpa [A,Zh] using FV (st:=st) (M:=M) (N:=N) (k:=3) (by omega) (by omega) (le_of_eq (by rw [hx.1,hres_len]))
  have Ki:(if isSq then Yi st M N (xs.take (M*N)) else Yi st M N (ys.take (M*N))) = Vj st M N (B 0 0):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 0 = A 0 0 from by funext i j; simp [A,B,hyx]]; exact QV
  have Ec:(if isSq then Yi st M N ((xs.drop (M*N)).take (M*N)) else Yi st M N ((ys.drop (M*N)).take (M*N))) = Vj st M N (B 0 1):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 1 = A 0 1 from by funext i j; simp [A,B,hyx]]; exact UY
  have Ed:(if isSq then Yi st M N ((xs.drop (Nat.mul 2 (M*N))).take (M*N)) else Yi st M N ((ys.drop (Nat.mul 2 (M*N))).take (M*N))) = Vj st M N (B 1 0):=by
    cases isSq
    · simpa [B,Zh] using KJ (st:=st) (M:=M) (N:=N) (k:=2) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 1 0 = A 1 0 from by funext i j; simp [A,B,hyx]]; exact UZ
  have Ee:(if isSq then Yi st M N (xs.drop (Nat.mul 3 (M*N))) else Yi st M N (ys.drop (Nat.mul 3 (M*N)))) = Vj st M N (B 1 1):=by
    cases isSq
    · simpa [B,Zh] using FV (st:=st) (M:=M) (N:=N) (k:=3) (by omega) (by omega) (le_of_eq (by rw [hy.1,hres_len]))
    · have hyx:=hsq rfl; rw [show B 1 1 = A 1 1 from by funext i j; simp [A,B,hyx]]; exact U2
  rw [Ki,Ec,Ed,Ee,QV,UY,UZ,U2,
    zj9 _ _ _ _ _ _ _ _ isSq (fun h =>by have hyx:=hsq h; exact ⟨by simp [A,B,hyx],by simp [A,B,hyx],by simp [A,B,hyx],by simp [A,B,hyx]⟩)]
  simp only [zbf st M N hN,zd0]
  have zpa:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 0 0) r c+Z6 M N (A 0 1) (B 0 1) r c+Z6 M N (A 1 0) (B 1 0) r c+Z6 M N (A 1 1) (B 1 1) r c) = Vt st M N (F 0 0):=rfl
  have zpb:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 0 1) r c+Z6 M N (A 0 1) (B 0 0) r c+Z6 M N (A 1 0) (B 1 1) r c+Z6 M N (A 1 1) (B 1 0) r c) = Vt st M N (F 0 1):=rfl
  have zpc:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 1 0) r c+Z6 M N (A 0 1) (B 1 1) r c+Z6 M N (A 1 0) (B 0 0) r c+Z6 M N (A 1 1) (B 0 1) r c) = Vt st M N (F 1 0):=rfl
  have zpd:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 1 1) r c+Z6 M N (A 0 1) (B 1 0) r c+Z6 M N (A 1 0) (B 0 1) r c+Z6 M N (A 1 1) (B 0 0) r c) = Vt st M N (F 1 1):=rfl
  rw [zpa,zpb,zpc,zpd]
  have ⟨h00l,h00h⟩:=UK (F 0 0) (Iw 0 (by decide) 0 (by decide))
  have ⟨h01l,h01h⟩:=UK (F 0 1) (Iw 0 (by decide) 1 (by decide))
  have ⟨h10l,h10h⟩:=UK (F 1 0) (Iw 1 (by decide) 0 (by decide))
  have ⟨h11l,h11h⟩:=UK (F 1 1) (Iw 1 (by decide) 1 (by decide))
  rw [h00l,h00h,h01l,h01h,h10l,h10h,h11l,h11h,
    Zg,Zg,Zg,Zg,
    Uv,Uv,Uv,Uv,
    zcb hM hN (Nat.mul_le_mul_right W Vv),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 0 0) (U 0 0)
      (fun i hi c hc =>⟨Kj 0 (by decide) 0 (by decide) i hi c hc,Kj 0 (by decide) 0 (by decide) i hi c hc⟩) (hfull_lt 0 (by decide) 0 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 0 1) (U 0 1)
      (fun i hi c hc =>⟨Kj 0 (by decide) 1 (by decide) i hi c hc,Kj 0 (by decide) 1 (by decide) i hi c hc⟩) (hfull_lt 0 (by decide) 1 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 1 0) (U 1 0)
      (fun i hi c hc =>⟨Kj 1 (by decide) 0 (by decide) i hi c hc,Kj 1 (by decide) 0 (by decide) i hi c hc⟩) (hfull_lt 1 (by decide) 0 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (U 1 1) (U 1 1)
      (fun i hi c hc =>⟨Kj 1 (by decide) 1 (by decide) i hi c hc,Kj 1 (by decide) 1 (by decide) i hi c hc⟩) (hfull_lt 1 (by decide) 1 (by decide))]
  refine ⟨by simp [hres_len]; ring,fun idx zE =>?_⟩
  rw [ziB _ _ _ _ (M*N) (by simp) (by simp) (by simp) idx]
  have hstep_blk:∀ a b (t:ℕ),a < 2 → b < 2 → t < M*N → idx = (2*a+b)*(M*N)+t →
      ((List.range (M*N)).map fun idx' =>(U a b (idx'/N) (idx' % N) +
        (if idx' % N < N - 1 then U a b (idx'/N) (N+idx' % N) else 0)) % 2^(Lc*W)).getD t 0 =
        word (2^W) Lc (zi q Center.B (Vl idxA idxB) (res.getD idx 0)):=by
    intro a b t ha hb ht hidx_eq
    have hdivM:t/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr ht
    have hmodN:t % N < N:=Nat.mod_lt t (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range ht,Option.map_some,Option.getD_some]
    have hfe:=hfold_eq a ha b hb (t/N) hdivM (t % N) hmodN
    rw [show t/N*N+t % N = t by rw [Nat.mul_comm,Nat.div_add_mod],← hidx_eq] at hfe
    rw [hfe]; exact za8 hq hLa hLb KV hvu hx hy zE
  split_ifs with c1 c2 c3
  · exact hstep_blk 0 0 idx (by decide) (by decide) c1 (by omega)
  · exact hstep_blk 0 1 (idx - M*N) (by decide) (by decide) (by omega) (by omega)
  · exact hstep_blk 1 0 (idx - 2*(M*N)) (by decide) (by decide) (by omega) (by omega)
  · exact hstep_blk 1 1 (idx - 3*(M*N)) (by decide) (by decide) (by rw [hres_len] at zE; omega) (by omega)
set_option maxHeartbeats 1200000 in
noncomputable def zud {q s ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hq:0 < q)
    (hM:1 ≤ M) (hN:1 ≤ N) (Jl:M < 256) (JM:N < 256) (hMN:4*M*N < 2^zV s)
    (KT:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (KU:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (KV:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hS:La+Lb+1 ≤ S) (Vv:Lc ≤ S)
    (hsq:isSq = true → ys = xs)
    (hv:zeh q M N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys) :
    zS q s (Vl idxA idxB) Lc res (Fq (zV s) M N S Lc isSq xs ys):=by
  unfold zeh at hv
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨⟨hvu,hlen⟩,hg1⟩,hg2⟩,htab⟩:=hv
  have hres_len:res.length = 4*(M*N):=Nat.eq_of_beq_eq_true hlen
  have hg1':g1^(2*M) % q = 1 % q:=Nat.eq_of_beq_eq_true hg1
  have hg2':g2^(2*N) % q = 1 % q:=Nat.eq_of_beq_eq_true hg2
  have hres_eq:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 = (g1^(a*M+i)*g2^(b*N+j)) % q :=
    fun a ha b hb i hi j hj =>Nat.eq_of_beq_eq_true (htab a ha b hb i hi j hj)
  have hnd:=(YZ hvu).1
  have hmul_iff:∀ a1 < 2,∀ b1 < 2,∀ i1 < M,∀ j1 < N,
      ∀ a2 < 2,∀ b2 < 2,∀ i2 < M,∀ j2 < N,
      ∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD ((2*a2+b2)*(M*N)+(i2*N+j2)) 0) % q =
        res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 ↔
      (a1*M+i1+(a2*M+i2)) % (2*M) = a*M+i ∧ (b1*N+j1+(b2*N+j2)) % (2*N) = b*N+j:=by
    intro a1 ha1 b1 hb1 i1 hi1 j1 hj1 a2 ha2 b2 hb2 i2 hi2 j2 hj2 a ha b hb i hi j hj
    rw [hres_eq a1 ha1 b1 hb1 i1 hi1 j1 hj1,hres_eq a2 ha2 b2 hb2 i2 hi2 j2 hj2]
    set X:=(a1*M+i1+(a2*M+i2)) % (2*M)
    set Y:=(b1*N+j1+(b2*N+j2)) % (2*N)
    have zxi:X < 2*M:=Nat.mod_lt _ (by omega)
    have zxj:Y < 2*N:=Nat.mod_lt _ (by omega)
    have hoa:X/M < 2:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hob:Y/N < 2:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hmod_eq:((g1^(a1*M+i1)*g2^(b1*N+j1)) % q *
        ((g1^(a2*M+i2)*g2^(b2*N+j2)) % q)) % q =
        res.getD ((2*(X/M)+Y/N)*(M*N)+(X % M*N+Y % N)) 0:=by
      rw [← Nat.mul_mod,show g1^(a1*M+i1)*g2^(b1*N+j1)*(g1^(a2*M+i2)*g2^(b2*N+j2)) =
          g1^(a1*M+i1+(a2*M+i2))*g2^(b1*N+j1+(b2*N+j2)) by rw [pow_add,pow_add]; ring]
      rw [Nat.mul_mod,UL hg1',UL hg2',← Nat.mul_mod]
      have hre:=hres_eq (X/M) hoa (Y/N) hob (X % M) (Nat.mod_lt _ (by omega)) (Y % N) (Nat.mod_lt _ (by omega))
      rw [show X/M*M+X % M = X by rw [Nat.mul_comm,Nat.div_add_mod],
          show Y/N*N+Y % N = Y by rw [Nat.mul_comm,Nat.div_add_mod]] at hre
      exact hre.symm
    rw [hmod_eq]
    have hlt_r1:X % M*N+Y % N < M*N:=JH (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hlt_r2:i*N+j < M*N:=JH hi hj
    have hlt1:(2*(X/M)+Y/N)*(M*N)+(X % M*N+Y % N) < res.length:=by
      rw [hres_len]; exact JH (by omega) hlt_r1
    have hlt2:(2*a+b)*(M*N)+(i*N+j) < res.length:=by
      rw [hres_len]; exact JH (by omega) hlt_r2
    simp only [List.getD,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2,Option.getD_some,
      List.Nodup.getElem_inj_iff hnd]
    constructor
    · intro heq
      obtain ⟨h1,h2⟩:=Fh hlt_r1 hlt_r2 heq
      obtain ⟨h3,h4⟩:=Fh (Nat.mod_lt _ (by omega)) hj h2
      have hda:X/M = a:=by
        rcases (by have:=Nat.zero_le (Y/N); omega:Y/N = 0 ∨ Y/N = 1) with hY0 | hY1 <;>
        rcases (by omega:b = 0 ∨ b = 1) with rfl | rfl <;> omega
      have hdb:Y/N = b:=by omega
      have Ya:X = a*M+i:=by
        have hdm:=Nat.div_add_mod X M
        rw [hda,h3,Nat.mul_comm] at hdm; exact hdm.symm
      have zdC:Y = b*N+j:=by
        have hdm:=Nat.div_add_mod Y N
        rw [hdb,h4,Nat.mul_comm] at hdm; exact hdm.symm
      exact ⟨Ya,zdC⟩
    · intro ⟨Ya,zdC⟩
      have hda:X/M = a:=by rw [Ya,Nat.mul_comm a M,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]
      have hma:X % M = i:=by rw [Ya,Nat.mul_comm a M,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
      have hdb:Y/N = b:=by rw [zdC,Nat.mul_comm b N,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
      have hmb:Y % N = j:=by rw [zdC,Nat.mul_comm b N,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
      rw [hda,hma,hdb,hmb]
  set W:=zV s; set st:=S*W
  have KE:0 < W:=by unfold W zV; split_ifs <;> decide
  have hst:0 < st:=Nat.mul_pos (by omega) KE
  let A:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i j =>xs.getD ((2*a+b)*(M*N)+(i*N+j)) 0
  let B:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i j =>ys.getD ((2*a+b)*(M*N)+(i*N+j)) 0
  let S0:ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0 0) (B 0 0) r c+Z6 M N (A 0 1) (B 0 1) r c +
                                    Z6 M N (A 1 0) (B 1 0) r c+Z6 M N (A 1 1) (B 1 1) r c
  let S1:ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0 0) (B 0 1) r c+Z6 M N (A 0 1) (B 0 0) r c +
                                    Z6 M N (A 1 0) (B 1 1) r c+Z6 M N (A 1 1) (B 1 0) r c
  let C0:ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0 0) (B 1 0) r c+Z6 M N (A 0 1) (B 1 1) r c +
                                    Z6 M N (A 1 0) (B 0 0) r c+Z6 M N (A 1 1) (B 0 1) r c
  let C1:ℕ → ℕ → ℕ:=fun r c =>Z6 M N (A 0 0) (B 1 1) r c+Z6 M N (A 0 1) (B 1 0) r c +
                                    Z6 M N (A 1 0) (B 0 1) r c+Z6 M N (A 1 1) (B 0 0) r c
  let XY:ℕ → ℕ → ℕ → ℕ → ℕ:=fun a b i c =>
    match a,b with
    | 0,0 =>S0 i c+C0 (M+i) c
    | 0,_ =>S1 i c+C1 (M+i) c
    | _,0 =>S0 (M+i) c+C0 i c
    | _,_ =>S1 (M+i) c+C1 i c
  have hfold_eq:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      XY a b i j+(if j < N - 1 then XY a (1 - b) i (N+j) else 0) =
      ∑ ZW ∈ range res.length,∑ Zr ∈ range res.length,
        if (res.getD ZW 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0 then
          xs.getD ZW 0*ys.getD Zr 0
        else 0:=by
    intro a ha b hb i hi j hj
    have hsplit4:∀ (f:ℕ → ℕ),∑ idx ∈ range (4*(M*N)),f idx =
        ∑ a' ∈ range 2,∑ b' ∈ range 2,∑ i' ∈ range M,∑ j' ∈ range N,f ((2*a'+b')*(M*N)+(i'*N+j')):=by
      intro f
      rw [Ut 4 (M*N),show (4:ℕ) = 2*2 by rfl,Ut 2 2]
      refine Finset.sum_congr rfl fun a' _ =>Finset.sum_congr rfl fun b' _ =>by
        rw [show a'*2+b' = 2*a'+b' by ring]; exact Ut M N _
    rw [hres_len,hsplit4]
    have hrhs:(∑ a1 ∈ range 2,∑ b1 ∈ range 2,∑ i1 ∈ range M,∑ j1 ∈ range N,
        ∑ Zr ∈ range (4*(M*N)),
          if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
          then xs.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,
          ∑ a1 ∈ range 2,∑ b1 ∈ range 2,∑ a2 ∈ range 2,∑ b2 ∈ range 2,
            if (a1*M+i1+(a2*M+i2)) % (2*M) = a*M+i ∧
               (b1*N+j1+(b2*N+j2)) % (2*N) = b*N+j
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
      have hinner:∀ a1 ∈ range 2,∀ b1 ∈ range 2,∀ i1 ∈ range M,∀ j1 ∈ range N,
          (∑ Zr ∈ range (4*(M*N)),
            if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD Zr 0) % q = res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
            then xs.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*ys.getD Zr 0 else 0) =
          ∑ i2 ∈ range M,∑ j2 ∈ range N,∑ a2 ∈ range 2,∑ b2 ∈ range 2,
            if (a1*M+i1+(a2*M+i2)) % (2*M) = a*M+i ∧
               (b1*N+j1+(b2*N+j2)) % (2*N) = b*N+j
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
        intro a1 ha1 b1 hb1 i1 hi1 j1 hj1; rw [hsplit4]
        have hrew:(∑ a2 ∈ range 2,∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
            if (res.getD ((2*a1+b1)*(M*N)+(i1*N+j1)) 0*res.getD ((2*a2+b2)*(M*N)+(i2*N+j2)) 0) % q =
              res.getD ((2*a+b)*(M*N)+(i*N+j)) 0
            then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0) =
            ∑ a2 ∈ range 2,∑ b2 ∈ range 2,∑ i2 ∈ range M,∑ j2 ∈ range N,
              if (a1*M+i1+(a2*M+i2)) % (2*M) = a*M+i ∧
                 (b1*N+j1+(b2*N+j2)) % (2*N) = b*N+j
              then A a1 b1 i1 j1*B a2 b2 i2 j2 else 0:=by
          refine Finset.sum_congr rfl fun a2 ha2 =>Finset.sum_congr rfl fun b2 hb2 =>
            Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
          have h:=hmul_iff a1 (Finset.mem_range.mp ha1) b1 (Finset.mem_range.mp hb1) i1 (Finset.mem_range.mp hi1) j1 (Finset.mem_range.mp hj1)
            a2 (Finset.mem_range.mp ha2) b2 (Finset.mem_range.mp hb2) i2 (Finset.mem_range.mp hi2) j2 (Finset.mem_range.mp hj2) a ha b hb i hi j hj
          by_cases hc:(a1*M+i1+(a2*M+i2)) % (2*M) = a*M+i ∧ (b1*N+j1+(b2*N+j2)) % (2*N) = b*N+j
          · rw [if_pos (h.mpr hc),if_pos hc]
          · rw [if_neg (fun h' =>hc (h.mp h')),if_neg hc]
        rw [hrew]
        conv_lhs =>arg 2; ext a2; rw [Finset.sum_comm]; arg 2; ext i2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
      rw [Finset.sum_congr rfl fun a1 ha1 =>Finset.sum_congr rfl fun b1 hb1 =>Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>hinner a1 ha1 b1 hb1 i1 hi1 j1 hj1]
      conv_lhs =>arg 2; ext a1; rw [Finset.sum_comm]; arg 2; ext i1; rw [Finset.sum_comm]; arg 2; ext j1; rw [Finset.sum_comm]; arg 2; ext i2; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ =>?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i2 _ =>Finset.sum_comm
    rw [hrhs]
    dsimp only [XY,S0,S1,C0,C1]
    have hif_sum:∀ (f:ℕ → ℕ → ℕ → ℕ → ℕ),
        (if j < N - 1 then ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,f i1 j1 i2 j2 else 0) =
        ∑ i1 ∈ range M,∑ j1 ∈ range N,∑ i2 ∈ range M,∑ j2 ∈ range N,if j < N - 1 then f i1 j1 i2 j2 else 0:=by
      intro f; split_ifs with h <;> simp
    have hmod2:∀ K x1 x2,0 < K → x1 < K → x2 < K →
        (x1+x2) % (2*K) = x1+x2 ∧
        (x1+(K+x2)) % (2*K) = (if x1+x2 < K then K+(x1+x2) else x1+x2 - K) ∧
        (K+x1+x2) % (2*K) = (if x1+x2 < K then K+(x1+x2) else x1+x2 - K) ∧
        (K+x1+(K+x2)) % (2*K) = x1+x2:=by
      intro K x1 x2 hK hx1 hx2
      have h1:(x1+(K+x2)) % (2*K) = if x1+x2 < K then K+(x1+x2) else x1+x2 - K:=by
        split_ifs with h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨Nat.mod_eq_of_lt (by omega),h1,?_,?_⟩
      · rw [show K+x1+x2 = x1+(K+x2) by omega]; exact h1
      · rw [show K+x1+(K+x2) = (x1+x2)+2*K by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have ha_c:a = 0 ∨ a = 1:=by omega
    have hb_c:b = 0 ∨ b = 1:=by omega
    rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;>
    · simp only [Nat.sub_zero,Nat.sub_self]
      simp_rw [zcc,← Finset.sum_add_distrib,hif_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 =>Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun i2 hi2 =>Finset.sum_congr rfl fun j2 hj2 =>?_
      have hi1':=Finset.mem_range.mp hi1; have hj1':=Finset.mem_range.mp hj1
      have hi2':=Finset.mem_range.mp hi2; have hj2':=Finset.mem_range.mp hj2
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      obtain ⟨hm0,hm1,hm2,hm3⟩:=hmod2 M i1 i2 (by omega) hi1' hi2'
      obtain ⟨hn0,hn1,hn2,hn3⟩:=hmod2 N j1 j2 (by omega) hj1' hj2'
      rw [hm0,hm1,hm2,hm3,hn0,hn1,hn2,hn3]
      have hM0:M ≠ 0:=by omega
      have hN0:N ≠ 0:=by omega
      by_cases hci:i1+i2 < M <;> by_cases hcj:j1+j2 < N
      · try simp only [hci,hcj,↓reduceIte]
        have hi_ne:i1+i2 ≠ M+i:=by omega
        have hi_ne2:M+(i1+i2) ≠ i:=by omega
        have hj_ne:j1+j2 ≠ N+j:=by omega
        have hj_ne2:N+(j1+j2) ≠ j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = j <;>
          (simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show M+(i1+i2) = M+i ↔ i1+i2 = i by omega,
            show N+(j1+j2) = N+j ↔ j1+j2 = j by omega]; try ring)
      · try simp only [hci,hcj,↓reduceIte]
        have hi_ne:i1+i2 ≠ M+i:=by omega
        have hi_ne2:M+(i1+i2) ≠ i:=by omega
        have hj_ne:j1+j2 ≠ j:=by omega
        have hj_ne2:j1+j2 - N ≠ N+j:=by omega
        by_cases ci:i1+i2 = i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show M+(i1+i2) = M+i ↔ i1+i2 = i by omega,
            show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show M+(i1+i2) = M+i ↔ i1+i2 = i by omega,
            show j1+j2 - N ≠ j by omega]
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show M+(i1+i2) = M+i ↔ i1+i2 = i by omega,
            show j1+j2 - N = j by omega]
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show M+(i1+i2) = M+i ↔ i1+i2 = i by omega,
            show j1+j2 - N ≠ j by omega]
      · try simp only [hci,hcj,↓reduceIte]
        have hi_ne:i1+i2 ≠ i:=by omega
        have hi_ne2:i1+i2 - M ≠ M+i:=by omega
        have hj_ne:j1+j2 ≠ N+j:=by omega
        have hj_ne2:N+(j1+j2) ≠ j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = j
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M = i by omega,
            show N+(j1+j2) = N+j ↔ j1+j2 = j by omega]; try ring
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M = i by omega,
            show N+(j1+j2) = N+j ↔ j1+j2 = j by omega]
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M ≠ i by omega,
            show N+(j1+j2) = N+j ↔ j1+j2 = j by omega]
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M ≠ i by omega,
            show N+(j1+j2) = N+j ↔ j1+j2 = j by omega]
      · try simp only [hci,hcj,↓reduceIte]
        have hi_ne:i1+i2 ≠ i:=by omega
        have hi_ne2:i1+i2 - M ≠ M+i:=by omega
        have hj_ne:j1+j2 ≠ j:=by omega
        have hj_ne2:j1+j2 - N ≠ N+j:=by omega
        by_cases ci:i1+i2 = M+i <;> by_cases cj:j1+j2 = N+j
        · have hjlt:j < N - 1:=by omega
          simp [ci,cj,hjlt,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M = i by omega,show j1+j2 - N = j by omega]; try ring
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M = i by omega,show j1+j2 - N ≠ j by omega]
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M ≠ i by omega,show j1+j2 - N = j by omega]
        · simp [ci,cj,hi_ne,hi_ne2,hj_ne,hj_ne2,hM0,hN0,
            show i1+i2 - M ≠ i by omega,show j1+j2 - N ≠ j by omega]
  have hfull_lt:∀ a < 2,∀ b < 2,∀ i < M,∀ j < N,
      XY a b i j+(if j < N - 1 then XY a (1 - b) i (N+j) else 0) < 2^st:=by
    intro a ha b hb i hi j hj
    rw [hfold_eq a ha b hb i hi j hj]
    exact zef KT KU hS (by rw [hres_len]; linarith) hvu hx hy _
  have KF:∀ a < 2,∀ b < 2,∀ i < M,∀ c < 2*N - 1,XY a b i c < 2^st:=fun a ha b hb i hi c hc =>by
    rcases VE (by omega:0 < N) (by omega:c < 2*N) with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=hfull_lt a ha b hb i hi c h1; omega
    · have:=hfull_lt a ha (1 - b) (by omega) i hi (c - N) (by omega)
      rw [show 1 - (1 - b) = b by omega,if_pos (by omega),show N+(c - N) = c by omega] at this
      omega
  have zpE:∀ r < 2*M,∀ c < 2*N - 1,S0 r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=KF 0 (by decide) 0 (by decide) r h1 c hc; change S0 r c+C0 (M+r) c < 2^st at this; omega
    · have:=KF 1 (by decide) 0 (by decide) (r - M) (by omega) c hc; change S0 (M+(r - M)) c+C0 (r - M) c < 2^st at this; rw [show M+(r - M) = r by omega] at this; omega
  have zpF:∀ r < 2*M,∀ c < 2*N - 1,S1 r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=KF 0 (by decide) 1 (by decide) r h1 c hc; change S1 r c+C1 (M+r) c < 2^st at this; omega
    · have:=KF 1 (by decide) 1 (by decide) (r - M) (by omega) c hc; change S1 (M+(r - M)) c+C1 (r - M) c < 2^st at this; rw [show M+(r - M) = r by omega] at this; omega
  have zo3:∀ r < 2*M,∀ c < 2*N - 1,C0 r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=KF 1 (by decide) 0 (by decide) r h1 c hc; change S0 (M+r) c+C0 r c < 2^st at this; omega
    · have:=KF 0 (by decide) 0 (by decide) (r - M) (by omega) c hc; change S0 (r - M) c+C0 (M+(r - M)) c < 2^st at this; rw [show M+(r - M) = r by omega] at this; omega
  have zo4:∀ r < 2*M,∀ c < 2*N - 1,C1 r c < 2^st:=fun r hr c hc =>by
    rcases VE (by omega:0 < M) hr with ⟨h1,_⟩ | ⟨h1,_⟩
    · have:=KF 1 (by decide) 1 (by decide) r h1 c hc; change S1 (M+r) c+C1 r c < 2^st at this; omega
    · have:=KF 0 (by decide) 1 (by decide) (r - M) (by omega) c hc; change S1 (r - M) c+C1 (M+(r - M)) c < 2^st at this; rw [show M+(r - M) = r by omega] at this; omega
  unfold Fq
  have hst_eq:Nat.mul S W = st:=rfl
  have I7:Nat.mul Lc W = Lc*W:=rfl
  have Ei:Nat.mul M N = M*N:=rfl
  simp only [bindN_eq,zeq,E1,hst_eq,I7,Ei]
  have QV:Yi st M N (xs.take (M*N)) = Vj st M N (A 0 0):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have UY:Yi st M N ((xs.drop (M*N)).take (M*N)) = Vj st M N (A 0 1):=by
    simpa [A] using KJ (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have UZ:Yi st M N ((xs.drop (Nat.mul 2 (M*N))).take (M*N)) = Vj st M N (A 1 0):=by
    simpa [A,Zh] using KJ (st:=st) (M:=M) (N:=N) (k:=2) (by omega) (by omega) (by rw [hx.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
  have U2:Yi st M N (xs.drop (Nat.mul 3 (M*N))) = Vj st M N (A 1 1):=by
    simpa [A,Zh] using FV (st:=st) (M:=M) (N:=N) (k:=3) (by omega) (by omega) (le_of_eq (by rw [hx.1,hres_len]))
  have Ki:(if isSq then Yi st M N (xs.take (M*N)) else Yi st M N (ys.take (M*N))) = Vj st M N (B 0 0):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=0) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 0 = A 0 0 from by funext i j; simp [A,B,hyx]]; exact QV
  have Ec:(if isSq then Yi st M N ((xs.drop (M*N)).take (M*N)) else Yi st M N ((ys.drop (M*N)).take (M*N))) = Vj st M N (B 0 1):=by
    cases isSq
    · simpa [B] using KJ (st:=st) (M:=M) (N:=N) (k:=1) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 0 1 = A 0 1 from by funext i j; simp [A,B,hyx]]; exact UY
  have Ed:(if isSq then Yi st M N ((xs.drop (Nat.mul 2 (M*N))).take (M*N)) else Yi st M N ((ys.drop (Nat.mul 2 (M*N))).take (M*N))) = Vj st M N (B 1 0):=by
    cases isSq
    · simpa [B,Zh] using KJ (st:=st) (M:=M) (N:=N) (k:=2) (by omega) (by omega) (by rw [hy.1,hres_len]; exact Nat.mul_le_mul_right _ (by decide))
    · have hyx:=hsq rfl; rw [show B 1 0 = A 1 0 from by funext i j; simp [A,B,hyx]]; exact UZ
  have Ee:(if isSq then Yi st M N (xs.drop (Nat.mul 3 (M*N))) else Yi st M N (ys.drop (Nat.mul 3 (M*N)))) = Vj st M N (B 1 1):=by
    cases isSq
    · simpa [B,Zh] using FV (st:=st) (M:=M) (N:=N) (k:=3) (by omega) (by omega) (le_of_eq (by rw [hy.1,hres_len]))
    · have hyx:=hsq rfl; rw [show B 1 1 = A 1 1 from by funext i j; simp [A,B,hyx]]; exact U2
  rw [Ki,Ec,Ed,Ee,QV,UY,UZ,U2,
    zj9 _ _ _ _ _ _ _ _ isSq (fun h =>by have hyx:=hsq h; exact ⟨by simp [A,B,hyx],by simp [A,B,hyx],by simp [A,B,hyx],by simp [A,B,hyx]⟩)]
  simp only [zbf st M N hN,zd0]
  have hS0:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 0 0) r c+Z6 M N (A 0 1) (B 0 1) r c+Z6 M N (A 1 0) (B 1 0) r c+Z6 M N (A 1 1) (B 1 1) r c) = Vt st M N S0:=rfl
  have hS1:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 0 1) r c+Z6 M N (A 0 1) (B 0 0) r c+Z6 M N (A 1 0) (B 1 1) r c+Z6 M N (A 1 1) (B 1 0) r c) = Vt st M N S1:=rfl
  have hC0:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 1 0) r c+Z6 M N (A 0 1) (B 1 1) r c+Z6 M N (A 1 0) (B 0 0) r c+Z6 M N (A 1 1) (B 0 1) r c) = Vt st M N C0:=rfl
  have hC1:Vt st M N (fun r c =>Z6 M N (A 0 0) (B 1 1) r c+Z6 M N (A 0 1) (B 1 0) r c+Z6 M N (A 1 0) (B 0 1) r c+Z6 M N (A 1 1) (B 0 0) r c) = Vt st M N C1:=rfl
  rw [hS0,hS1,hC0,hC1]
  have ⟨hs0l,hs0h⟩:=UK S0 zpE
  have ⟨hs1l,hs1h⟩:=UK S1 zpF
  have ⟨hc0l,hc0h⟩:=UK C0 zo3
  have ⟨hc1l,hc1h⟩:=UK C1 zo4
  rw [hs0l,hs0h,hs1l,hs1h,hc0l,hc0h,hc1l,hc1h,
    Zg,Zg,Zg,Zg,
    Uv,Uv,Uv,Uv]
  have zpR:(fun i c =>S0 i c+C0 (M+i) c) = XY 0 0:=rfl
  have zpS:(fun i c =>S1 i c+C1 (M+i) c) = XY 0 1:=rfl
  have zpT:(fun i c =>S0 (M+i) c+C0 i c) = XY 1 0:=rfl
  have zpU:(fun i c =>S1 (M+i) c+C1 i c) = XY 1 1:=rfl
  rw [zpR,zpS,zpT,zpU,
    zcb hM hN (Nat.mul_le_mul_right W Vv),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (XY 0 0) (XY 0 1)
      (fun i hi c hc =>⟨KF 0 (by decide) 0 (by decide) i hi c hc,KF 0 (by decide) 1 (by decide) i hi c hc⟩) (hfull_lt 0 (by decide) 0 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (XY 0 1) (XY 0 0)
      (fun i hi c hc =>⟨KF 0 (by decide) 1 (by decide) i hi c hc,KF 0 (by decide) 0 (by decide) i hi c hc⟩) (hfull_lt 0 (by decide) 1 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (XY 1 0) (XY 1 1)
      (fun i hi c hc =>⟨KF 1 (by decide) 0 (by decide) i hi c hc,KF 1 (by decide) 1 (by decide) i hi c hc⟩) (hfull_lt 1 (by decide) 0 (by decide)),
    UN hst (Nat.mul_le_mul_right W Vv) hN Jl JM (XY 1 1) (XY 1 0)
      (fun i hi c hc =>⟨KF 1 (by decide) 1 (by decide) i hi c hc,KF 1 (by decide) 0 (by decide) i hi c hc⟩) (hfull_lt 1 (by decide) 1 (by decide))]
  refine ⟨by simp [hres_len]; ring,fun idx zE =>?_⟩
  rw [ziB _ _ _ _ (M*N) (by simp) (by simp) (by simp) idx]
  have hstep_blk:∀ a b (t:ℕ),a < 2 → b < 2 → t < M*N → idx = (2*a+b)*(M*N)+t →
      ((List.range (M*N)).map fun idx' =>(XY a b (idx'/N) (idx' % N) +
        (if idx' % N < N - 1 then XY a (1 - b) (idx'/N) (N+idx' % N) else 0)) % 2^(Lc*W)).getD t 0 =
        word (2^W) Lc (zi q Center.B (Vl idxA idxB) (res.getD idx 0)):=by
    intro a b t ha hb ht hidx_eq
    have hdivM:t/N < M:=(Nat.div_lt_iff_lt_mul (by omega)).mpr ht
    have hmodN:t % N < N:=Nat.mod_lt t (by omega)
    simp only [List.getD,List.getElem?_map,List.getElem?_range ht,Option.map_some,Option.getD_some]
    have hfe:=hfold_eq a ha b hb (t/N) hdivM (t % N) hmodN
    rw [show t/N*N+t % N = t by rw [Nat.mul_comm,Nat.div_add_mod],← hidx_eq] at hfe
    rw [hfe]; exact za8 hq hLa hLb KV hvu hx hy zE
  split_ifs with c1 c2 c3
  · exact hstep_blk 0 0 idx (by decide) (by decide) c1 (by omega)
  · exact hstep_blk 0 1 (idx - M*N) (by decide) (by decide) (by omega) (by omega)
  · exact hstep_blk 1 0 (idx - 2*(M*N)) (by decide) (by decide) (by omega) (by omega)
  · exact hstep_blk 1 1 (idx - 3*(M*N)) (by decide) (by decide) (by rw [hres_len] at zE; omega) (by omega)

end OuterKronecker

end B6f45

end
