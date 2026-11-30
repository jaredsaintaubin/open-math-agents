import Mathlib

/-! A factorial bound for the logarithmic moment of the prime divisors used by the sieve. -/
namespace Erdos1052.PrimeSieve
open Finset

theorem primeLogMoment {m : ℕ} (mp : 0 < m) (P : Finset ℕ)
    (data : ∀q∈P,q.Prime ∧ q ≤ m) : (∑q∈P,Real.log q/(q:ℝ)) ≤ 2*Real.log m := by
  let M := m.factorial
  have Mpos : 0<M := Nat.factorial_pos _
  have inc : P⊆M.primeFactors := fun q hq=>Nat.mem_primeFactors.mpr
    ⟨(data q hq).1,Nat.dvd_factorial (data q hq).1.pos (data q hq).2,Mpos.ne'⟩
  have logf : (∑q∈M.primeFactors,(M.factorization q:ℝ)*Real.log q)=Real.log M := by
    have nat : ∏q∈M.primeFactors,q^M.factorization q=M := Nat.prod_factorization_pow_eq_self Mpos.ne'
    have eq := congrArg (fun x : ℕ=>(x:ℝ)) nat
    push_cast at eq
    conv_rhs => rw [←eq,Real.log_prod (f:=fun q : ℕ=>(q:ℝ)^M.factorization q)
      (fun q hq=>(pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos : 0<(q:ℝ)) _).ne')]
    simp only [Real.log_pow]
  have point (q : ℕ) (hq : q∈P) : (m:ℝ)*(Real.log q/(q:ℝ)) ≤
      2*((M.factorization q:ℝ)*Real.log q) := by
    obtain ⟨qp,sm⟩ := data q hq
    let k := m/q
    have div : (q*k).factorial∣M := Nat.factorial_dvd_factorial (Nat.mul_div_le m q)
    have val := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) Mpos.ne').mpr div q
    rw [Nat.factorization_factorial_mul qp] at val
    have one : 1≤k := Nat.div_pos sm qp.pos
    have eu : m<q*(k+1) := Nat.lt_mul_div_succ _ qp.pos
    have bd : m ≤ 2*(M.factorization q)*q := by
      have kk : k+1 ≤ 2*(M.factorization q) := by omega
      nlinarith [Nat.mul_le_mul_left q kk]
    have cast : (m:ℝ)≤2*(M.factorization q:ℝ)*q := by exact_mod_cast bd
    rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr qp.pos)]
    nlinarith [mul_le_mul_of_nonneg_right cast (Real.log_nonneg (show 1≤(q:ℝ) by exact_mod_cast qp.one_le))]
  have step := sum_le_sum point
  rw [←mul_sum,←mul_sum] at step
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ=>(M.factorization q:ℝ)*Real.log q)
    inc (fun q hq _=>mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)))
  rw [logf] at total
  have upper := Real.log_le_log (Nat.cast_pos.mpr Mpos : 0<(M:ℝ))
    (show (M:ℝ)≤(m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow m)
  rw [Real.log_pow] at upper
  apply le_of_mul_le_mul_left (a:=(m:ℝ)) _ (Nat.cast_pos.mpr mp)
  nlinarith only [step,total,upper]

#print axioms primeLogMoment
end Erdos1052.PrimeSieve
