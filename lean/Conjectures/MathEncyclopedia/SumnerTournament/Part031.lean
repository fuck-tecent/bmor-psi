import Conjectures.MathEncyclopedia.SumnerTournament.Part030

section
namespace SumnerEnd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem last (N b C P p u H E : ℤ)
    (hb : 2 ≤ b) (hc : 0 ≤ C) (hN : N = 2*b+C)
    (hP : b-P ≤ C) (hp : p ≤ P-2) (hbP : P ≤ b-2)
    (hu : 0 ≤ u) (hup : u < p) (hH : H ≤ N-b+C-3)
    (lo : (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E)
    (hi : 2*E ≤ 2*(N+u)*(p-u)+2*(2*b-2*P-3)*b+(b-(p-u))^2) :
    False := by
  subst N
  have a : 0 ≤ 2*(u+1)*(2*b+C-b+C-3-H) := mul_nonneg (by omega) (by omega)
  have d : 0 ≤ (b-p)*(C+P-p-(b-p)) := mul_nonneg (by omega) (by omega)
  have c : 0 ≤ C*(4*b+C-2*p-2*u-3-(b-p)) := mul_nonneg hc (by omega)
  have e : 0 ≤ (P-p)*(4*b-(b-p)) := mul_nonneg (by omega) (by omega)
  linarith only [lo,hi,a,d,c,e,hb,hu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem high (N M S h a d Q J H pa pd : ℤ)
    (s : S+M=N) (num : 0 ≤ h) (size : S+1+h=a) (tot : d+a=N)
    (quota : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < S+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : H < 2*(a-J)) (descent : Q < M → 2*a < H) :
    M ≤ Q ∧ H ≤ 2*S-M-3 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem targets (N M b s i f u P Q H : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (core : M ≤ Q ∧ H ≤ 2*(b+s)-M-3)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) :
    let p := M-s-2
    let C := N-2*b
    2 ≤ s ∧ s ≤ C ∧ b-P ≤ C ∧ p ≤ P-2 ∧ p ≤ f ∧ 2*i ≤ b-1 ∧
    H ≤ N-b+C-3 ∧ s-2 ≤ p ∧ 2*b-2 ≤ N+u := by dsimp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem placement (N M b s i f u P Q H j m : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (core : M ≤ Q ∧ H ≤ 2*(b+s)-M-3)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) (del : P+1-i ≤ j) (rest : m ≤ b-i-j) :
    let r := N-1-u
    let t := M-s-2-u
    m ≤ b-P-1 ∧ 2*i ≤ r-m ∧ i+t-j ≤ r-2*f+1 ∧ t-j ≤ i ∧
      b-P-1 ≤ r-b ∧ 2*i ≤ r-1 := by dsimp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem all (N M b s i f u P Q J H h a d pa pd E g : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (num : 0 ≤ h) (inc : b+s+1+h=a) (tot : d+a=N)
    (inq : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < b+s+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : H < 2*(a-J)) (descent : Q < M → 2*a < H)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) (good : g ≤ 2*(b-P)-3)
    (lo : (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E)
    (hi : 2*E ≤ 2*(N+u)*(M-s-2-u)+2*g*b+(b-(M-s-2-u))^2) :
    False := by
  have core := high N M (b+s) h a d Q J H pa pd (by omega) num inc tot inq out
    sweep leaves noShort descent
  have ok := targets N M b s i f u P Q H size order small side dir nonneg quota
    core count top fail
  dsimp at ok
  apply last N b (N-2*b) P (M-s-2) u H E (by omega) (by omega) (by omega)
    (by omega) (by omega) quota top fail (by omega) lo
  have pos : 0 ≤ (2*b-2*P-3-g)*b := mul_nonneg (by omega) (by omega)
  linarith only [hi,pos]

end SumnerEnd
end
