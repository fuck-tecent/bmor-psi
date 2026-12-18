import Conjectures.MathEncyclopedia.SumnerTournament.Part032

section
namespace SinkCut

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem host (m k s d N n h : ℤ)
    (hd : d = m+s) (hN : N = m+k+s) (hn : n = N+1) (hh : h = n+(d+1)-2) :
    h = 2*d+k ∧ h-(s+2) = n+(m-1)-2 ∧
      (∀ A : ℤ, h-(N-A) = d+A) := by
  constructor
  · omega
  constructor
  · omega
  intro A
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota (m k s P q : ℤ)
    (gt : 2*s < k) (lo : 3 ≤ k) (cap : m ≤ k+s+1)
    (size : P ≤ m-2) (hq : q ≤ max 0 (max (P-s) (s-2))) :
    q ≤ k-1 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem low (m k s N A l R : ℤ)
    (mh : 2*s < m) (kh : 2*s < k) (lo : 0 ≤ s)
    (hN : N = m+k+s) (size : A ≤ m-3) (num : m+s+1 ≤ R)
    (count : l ≤ 2*s+1) :
    2*s < N-A ∧ 2*m ≤ 2*R-(l+1) ∧ 2*s+2 ≤ R := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (P e J LP LB LF tB tF cB cF : ℤ)
    (p : P = LB-cB-1) (q : e = LP+LF-cF-2)
    (terB : LB ≤ J+tB) (terF : LF ≤ J+tF)
    (outB : tB+LP-1 ≤ cB) (outF : tF-1 ≤ cF) :
    P+e ≤ 2*J-1 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem leaves (m k s N d A P q J : ℤ)
    (hd : d = m+s) (hN : N = m+k+s) (gt : 2*s < k) (cap : m ≤ k+s+1)
    (size : A ≤ m-3) (hq : q ≤ P) (dlt : k < A+q)
    (charge : P+A ≤ 2*J-1) :
    k+2 ≤ 2*J ∧ s < J ∧ d-J ≤ N-A := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem marks (m k s P q A J L d Q g h : ℤ)
    (lo : 3 ≤ k) (cap : k ≤ m+s+1) (hd : d = m+s)
    (hh : h = 2*d+k) (gq : d+Q ≤ g) (nonneg : 0 ≤ Q)
    (hq : q ≤ P) (dlt : k < A+q) (charge : P+A ≤ 2*J-1)
    (nleaves : J ≤ L) (few : 2*L < d-Q) (child : A ≤ L-1) :
    2*A ≤ d-Q-3 ∧ 6 ≤ d ∧ h < 4*(g-1) ∧ 2 ≤ g := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem branch_X (M K s N A P q J L h δ : ℤ)
    (gt : 2*s < K) (cap : M ≤ K+s+1) (hN : N = M+K+s)
    (hh : h = 2*M+2*s+K) (hq : q ≤ P) (dlt : δ = A+q-K)
    (charge : P+A ≤ 2*J-1) (nleaves : J ≤ L)
    (few : 2*L < M+s-(s+1)) (child : A ≤ L-1) :
    δ ≤ s-2 ∧ 4*(s+δ) < 4*(N-A)-h-4 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem branch_Y (M K s N A P q J L h δ : ℤ)
    (gt : 2*s < K) (cap : K ≤ M) (hN : N = M+K+s)
    (hh : h = 2*K+2*s+M) (hq : q ≤ max 0 (max (P-s) (s-2)))
    (dlt : δ = A+q-M) (pos : 0 < δ) (base : A ≤ K-3)
    (charge : P+A ≤ 2*J-1) (nleaves : J ≤ L)
    (few : 2*L < K+s) (child : A ≤ L-1) :
    q ≤ s-2 ∧ 2*δ ≤ s ∧ 4*(s+δ) < 4*(N-A)-h-4 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem difference (a g : ℤ) : 4*a*(g-a) ≤ g*g := by
  nlinarith [sq_nonneg (2*a-g)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair (g h D C : ℤ)
    (num : 2 ≤ g) (enough : h < 4*(g-1)) (slack : 4*C ≤ 4*D-h-4)
    (failure : 4*(D-C)*g*(g-1) ≤ h*g*g) :
    False := by
  have h₁ := mul_le_mul_of_nonneg_right (show h+4 ≤ 4*(D-C) by omega)
    (show 0 ≤ g-1 by omega)
  have h₂ := mul_lt_mul_of_pos_right (show h*g < 4*(D-C)*(g-1) by
    nlinarith only [h₁,enough]) (show 0 < g by omega)
  nlinarith only [h₂,failure]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem finish (m k s d A q δ : ℤ)
    (hd : d = m+s) (dlt : δ = A+q-k) :
    d+k-q-1-(s-δ) = m-1+A := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mixed (M K s N u Q i f p : ℤ)
    (gt : 2*s < K) (lo : 3 ≤ K) (cap : K ≤ M)
    (cent : M ≤ K+s+1) (hN : N = M+K+s) (hn : 0 ≤ s)
    (hQ : Q = s+1) (size : f = K-1-i)
    (small : p ≤ max (Q-i) i) (sweep : N+1 < N-K+1+p+f)
    (miss : u < max 0 (max (M-2-(K+s)) (max (K-2-s) (s-2))))
    (gap : N-1-u < N-K+1+i+p) : False := by omega

end SinkCut
end
