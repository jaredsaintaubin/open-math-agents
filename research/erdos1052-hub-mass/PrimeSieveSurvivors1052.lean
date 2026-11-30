import PrimeSieveWeights1052

/-! Apply the finite sieve to prime candidates in one dyadic block. -/
namespace Erdos1052.PrimeSieve
open Finset

def sieveIndex (j : ℕ) := j/128+1
def smallPrimes (j : ℕ) := Nat.primesLE (2^sieveIndex j) \ insert 2 {3}

theorem smallData {j q : ℕ} (hq : q∈smallPrimes j) :
    q.Prime ∧ 5≤q ∧ q≤2^sieveIndex j := by
  obtain ⟨h,no⟩ := mem_sdiff.mp hq
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
  refine ⟨pr,?_,le⟩
  by_contra! lt
  interval_cases q <;> norm_num at *

theorem survivors (j : ℕ) (Q W : Finset ℕ)
    (avoid : ∀p∈W,p.Prime ∧ p.log2=j ∧ ∀q∈Q,¬q∣p+1) :
    (W.card:ℝ)*(∏q∈smallPrimes j,(1+odds Q q)) ≤ (2*(2+2^64):ℝ)*2^j := by
  let b := sieveIndex j
  let Z := 2^(16*b)
  let P := smallPrimes j
  let G := normalizer P Z (odds Q)
  have bp : 0<b := Nat.succ_pos _
  have above {p q : ℕ} (hp : p∈W) (hq : q∈P) : q<p := by
    have qd := smallData hq
    have ⟨pr,logeq,_⟩ := avoid p hp
    have lb := Nat.log2_self_le pr.ne_zero
    rw [logeq] at lb
    have qmax := qd.2.2
    change q≤2^(j/128+1) at qmax
    by_cases low : j<2
    · interval_cases j <;> norm_num at qmax <;> have := qd.2.1 <;> omega
    · exact qmax.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2) (by omega : j/128+1<j)).trans_le lb)
  have allowed (p : ℕ) (hp : p∈W) (q : ℕ) (hq : q∈P) : score Q q (p%q)=odds Q q := by
    have pr := (avoid p hp).1
    have qp := (smallData hq).1
    have lt := above hp hq
    have nd : p%q≠0 := fun eq=>Nat.ne_of_lt lt ((Nat.prime_dvd_prime_iff_eq qp pr).mp (Nat.dvd_of_mod_eq_zero eq))
    unfold score
    apply if_neg
    by_cases mem : q∈Q
    · simp only [badResidues,if_pos mem,mem_insert,mem_singleton]
      rintro (z|z)
      · exact nd z
      · apply (avoid p hp).2.2 q mem
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,z,Nat.mod_eq_of_lt qp.one_lt,show q-1+1=q by have := qp.pos; omega,Nat.mod_self]
    · simpa [badResidues,mem] using nd
  have inside : W⊆range (2^(j+1)) := by
    intro p hp
    exact mem_range.mpr ((avoid p hp).2.1 ▸ (Nat.lt_log2_self : p<2^(p.log2+1)))
  have fs := finiteSieve (Z:=Z) (P:=P) (fun q hq=>(smallData hq).1)
    (fun q hq=>(oddsData Q (smallData hq).2.1).1)
    (fun q hq=>(localMoments Q (smallData hq).2.1).1)
    (fun q hq=>(localMoments Q (smallData hq).2.1).2.1)
    (fun q hq=>(localMoments Q (smallData hq).2.1).2.2) inside allowed
  have empty : ∅∈trunc P Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa only [modulus,prod_empty] using (Nat.one_le_two_pow (n:=16*b))⟩
  have one : 1≤G := by
    have v := single_le_sum (s:=trunc P Z) (f:=fun S=>∏q∈S,odds Q q) (fun S hs=>prod_nonneg
      (fun q hq=>(oddsData Q (smallData (mem_powerset.mp (mem_filter.mp hs).1 hq)).2.1).1)) empty
    change 1≤∑S∈trunc P Z,∏q∈S,odds Q q
    simpa only [prod_empty] using v
  have zerr : Z^4≤(2:ℕ)^64*2^j := by
    change ((2:ℕ)^(16*(j/128+1)))^4≤2^64*2^j
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have err : (Z:ℝ)^4 ≤ 2^64*(2:ℝ)^j := by exact_mod_cast zerr
  change (W.card:ℝ)*G^2 ≤ ((2^(j+1):ℕ):ℝ)*G+(Z:ℝ)^4 at fs
  push_cast at fs
  rw [pow_succ (2:ℝ) j] at fs
  have wg : (W.card:ℝ)*G ≤ (2+2^64)*(2:ℝ)^j := by
    apply le_of_mul_le_mul_right (a:=G) _ (by linarith only [one])
    have non : (0:ℝ)≤2^64*(2:ℝ)^j := by positivity
    nlinarith only [fs,err,mul_le_mul_of_nonneg_left one non]
  have norm := sieveDenominator P Q bp (fun q hq=>smallData hq)
  change _ ≤ 2*G at norm
  nlinarith only [wg,mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg W.card)]

#print axioms survivors
end Erdos1052.PrimeSieve
