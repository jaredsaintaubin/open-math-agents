import BinaryOddReturn1052

/-! The least repeated odd prime cannot escape at bounded harmonic mass
unless the binary exponent becomes divisible by arbitrarily large powers of two. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham

theorem repeatedFermatOfChain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (mod4 : 4∣n.factorization 2)
    (three : 3∈simples n) (five : 5∈simples n) :
    ∃k t r : ℕ,2≤k ∧ Odd t ∧ n.factorization 2=2^k*t ∧ r∈repeats n ∧
      r%3=2 ∧ r∣Nat.fermatNumber k ∧ 2^(k+2)∣r-1 ∧ r≤Nat.fermatNumber k := by
  obtain ⟨k,t,ot,eq⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have low : 2≤k := by
    by_contra! lt
    obtain ⟨v,hv⟩ := ot
    rw [eq,hv] at mod4
    interval_cases k <;> norm_num at mod4 <;> omega
  have res : Nat.fermatNumber k%3=2 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨r,rm,r3,_⟩ := oddValuationModThree _ res
  have prime := Nat.prime_of_mem_primeFactors rm
  have dvd := Nat.dvd_of_mem_primeFactors rm
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k r (by omega) prime dvd
  have bp : 0<b := by
    by_contra! z
    rw [show b=0 by omega] at hb
    simp only [zero_mul,zero_add] at hb
    exact prime.ne_one hb
  have pow : 8≤2^(k+2) := (show 8≤(2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ge : 5<r := by
    have prod := Nat.mul_le_mul_right (2^(k+2)) (show 1≤b by omega)
    rw [one_mul] at prod
    omega
  have d : Nat.fermatNumber k∣2^n.factorization 2+1 := by
    rw [eq,pow_mul]
    simpa only [Nat.fermatNumber,one_pow] using ot.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  have h2m : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have rn := odd_prime_mem hn prime (by omega) (dvd.trans (d.trans (by
    simpa only [Nat.add_comm] using succ_dvd hn h2m)))
  have rep : r∈repeats n := by
    refine mem_repeats.mpr ⟨rn,by omega,?_⟩
    intro one
    have sm := mem_simples.mpr ⟨rn,(by omega : r≠2),one⟩
    have eq5 : r=5 := FableTwoModFour1052.simple_parent_unique hn three sm five (by omega) (by decide)
    omega
  refine ⟨k,t,r,low,ot,eq,rep,r3,dvd,?_,Nat.le_of_dvd (by unfold Nat.fermatNumber; positivity) dvd⟩
  exact ⟨b,by rw [hb,Nat.add_sub_cancel]; exact Nat.mul_comm ..⟩

theorem smallRepeated_of_binary_order (H : ℝ) (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H → (¬2^D∣n.factorization 2) → ∃r∈repeats n,r≤B := by
  obtain ⟨B,guar⟩ := smallRepeated_or_chain H
  refine ⟨max B (Nat.fermatNumber D),?_⟩
  intro n hn ha harm notdvd
  rcases guar n hn ha harm with ⟨r,hr,rb⟩|⟨four,three,five,_⟩
  · exact ⟨r,hr,rb.trans (le_max_left ..)⟩
  obtain ⟨k,t,r,_,_,eq,rep,_,_,_,rb⟩ := repeatedFermatOfChain hn (by omega) four three five
  have less : k<D := by
    by_contra! ge
    exact notdvd (eq ▸ (pow_dvd_pow 2 ge).trans (dvd_mul_right _ _))
  have mono : Nat.fermatNumber k≤Nat.fermatNumber D := by
    unfold Nat.fermatNumber
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) less.le)) _
  exact ⟨r,rep,(rb.trans mono).trans (le_max_right ..)⟩

#print axioms repeatedFermatOfChain
#print axioms smallRepeated_of_binary_order
end Erdos1052.RepeatedMassSieve
