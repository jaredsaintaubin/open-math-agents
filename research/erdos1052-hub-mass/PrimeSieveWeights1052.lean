import PrimeSieveNormalize1052

/-! The local weights for detecting both q not dividing a prime and q not
dividing its successor, and the denominator of their upper sieve. -/
namespace Erdos1052.PrimeSieve
open Finset

def badResidues (Q : Finset ℕ) (q : ℕ) : Finset ℕ := if q∈Q then {0,q-1} else {0}
noncomputable def odds (Q : Finset ℕ) (q : ℕ) : ℝ :=
  (badResidues Q q).card/((q:ℝ)-(badResidues Q q).card)
noncomputable def score (Q : Finset ℕ) (q x : ℕ) : ℝ :=
  if x∈badResidues Q q then -1 else odds Q q

theorem badData (Q : Finset ℕ) {q : ℕ} (ql : 5≤q) : badResidues Q q⊆range q ∧
    1≤(badResidues Q q).card ∧ (badResidues Q q).card≤2 := by
  have nz : 0≠q-1 := by omega
  by_cases h : q∈Q
  · simp [badResidues,h,nz,insert_subset_iff,mem_range]; omega
  · simp [badResidues,h,mem_range]; omega

theorem oddsData (Q : Finset ℕ) {q : ℕ} (ql : 5≤q) :
    0≤odds Q q ∧ odds Q q≤1 ∧ odds Q q/(1+odds Q q)=(badResidues Q q).card/(q:ℝ) := by
  obtain ⟨_,lo,hi⟩ := badData Q ql
  set k := (badResidues Q q).card
  have kr : (k:ℝ)≤2 := by exact_mod_cast hi
  have qr : (5:ℝ)≤q := by exact_mod_cast ql
  have den : 0<(q:ℝ)-k := by linarith
  have pos : 0≤odds Q q := div_nonneg (Nat.cast_nonneg _) den.le
  refine ⟨pos,(div_le_one den).mpr (by linarith),?_⟩
  have nz : (q:ℝ)≠0 := by linarith
  unfold odds
  change ((k:ℝ)/(q-k))/(1+k/(q-k))=k/q
  field_simp
  ring

theorem localMoments (Q : Finset ℕ) {q : ℕ} (ql : 5≤q) :
    (∀x,|score Q q x|≤1) ∧ (∑i∈range q,score Q q i)=0 ∧
    (∑i∈range q,score Q q i^2)=(q:ℝ)*odds Q q := by
  let B := badResidues Q q
  let k := B.card
  let a := odds Q q
  obtain ⟨inc,lo,hi⟩ := badData Q ql
  obtain ⟨pos,up,_⟩ := oddsData Q ql
  have wc : ((range q\B).card:ℝ)=(q:ℝ)-k := by
    rw [card_sdiff_of_subset inc,card_range,Nat.cast_sub (by omega)]
  have den : 0<(q:ℝ)-k := by
    have := (by exact_mod_cast ql : (5:ℝ)≤q)
    have := (by exact_mod_cast hi : (k:ℝ)≤2)
    linarith
  have eq : ((q:ℝ)-k)*a=k := by dsimp [a,odds,k,B] at *; field_simp
  refine ⟨fun x=>?_,?_,?_⟩
  · unfold score
    split <;> simp [abs_of_nonneg pos,up]
  · rw [←sum_sdiff inc (f:=score Q q)]
    have inB (i : ℕ) (h : i∈B) : score Q q i= -1 := if_pos h
    have outB (i : ℕ) (h : i∈range q\B) : score Q q i=a := if_neg (mem_sdiff.mp h).2
    rw [sum_congr rfl outB,sum_congr rfl inB]
    simp only [sum_const,nsmul_eq_mul,wc]
    change ((q:ℝ)-k)*a+k*(-1)=0
    linarith
  · rw [←sum_sdiff inc (f:=fun i=>(score Q q i)^2)]
    have inB (i : ℕ) (h : i∈B) : score Q q i^2=1 := by rw [score,if_pos h]; norm_num
    have outB (i : ℕ) (h : i∈range q\B) : score Q q i^2=a^2 := by rw [score,if_neg (mem_sdiff.mp h).2]
    rw [sum_congr rfl outB,sum_congr rfl inB]
    simp only [sum_const,nsmul_eq_mul,wc,mul_one]
    change ((q:ℝ)-k)*a^2+k=q*a
    nlinarith [congrArg (·*a) eq]

theorem sieveDenominator (P Q : Finset ℕ) {b : ℕ} (bp : 0<b)
    (ps : ∀q∈P,q.Prime ∧ 5≤q ∧ q≤2^b) :
    (∏q∈P,(1+odds Q q)) ≤ 2*normalizer P (2^(16*b)) (odds Q) := by
  have zp : 0<(2:ℕ)^b := by positivity
  apply halfNormalizer (one_lt_pow₀ (by decide) (by omega)) (fun q hq=>(ps q hq).1)
    (fun q hq=>(oddsData Q (ps q hq).2.1).1)
  have each (q : ℕ) (hq : q∈P) : odds Q q/(1+odds Q q)*Real.log q ≤ 2*(Real.log q/(q:ℝ)) := by
    rw [(oddsData Q (ps q hq).2.1).2.2]
    have kr : ((badResidues Q q).card:ℝ)≤2 := by exact_mod_cast (badData Q (ps q hq).2.1).2.2
    have qr : (0:ℝ)<q := Nat.cast_pos.mpr (ps q hq).1.pos
    have logpos := Real.log_nonneg (by exact_mod_cast (ps q hq).1.one_le : 1≤(q:ℝ))
    rw [div_mul_eq_mul_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kr logpos) qr.le
  have h := sum_le_sum each
  rw [←mul_sum] at h
  have le := primeLogMoment zp P (fun q hq=>⟨(ps q hq).1,(ps q hq).2.2⟩)
  push_cast at le ⊢
  rw [Real.log_pow] at le ⊢
  push_cast
  nlinarith only [h,le,mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

#print axioms sieveDenominator
#print axioms localMoments
end Erdos1052.PrimeSieve
