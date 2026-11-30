import DenseExceptionalReduction1052

/-! The cutoff for a small repeated odd prime depends only on the number of hub ends.
A hub end is a simple odd prime `p` such that the least odd prime factor of `p + 1`
is a repeated prime. The binary exponent is not in the cutoff. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052

/-- The cutoff `(⌊log₂ (max M 2)⌋ + 2) ^ K`, where `M` is the number of hub ends. -/
def hubCutoff (n K : ℕ) := (((hubEnds n).card-2+2).log2+2)^K

theorem hubCutoff_mono (n : ℕ) {K L : ℕ} (le : K≤L) : hubCutoff n K≤hubCutoff n L :=
  Nat.pow_le_pow_right (by omega) le

theorem hubCountWitness (b : ℕ) (H : ℝ) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → exceptionalMass n (hubCutoff n K) b≤H → ∃r∈repeats n,r≤B := by
  apply witnessFromHubs (fun n K=>exceptionalMass n (hubCutoff n K) b) H
  intro ε ep
  obtain ⟨K,A,tail⟩ := simpleTailByBound b H ep
  refine ⟨K,A,fun n hn cap high=>?_⟩
  exact tail n ((hubEnds n).card-2) hn cap (hubEnds n) (filter_subset ..) (by omega) high

/-- Some repeated odd prime is at most a fixed power of the logarithm of the number of hub ends. -/
theorem leastRepeatedHubCount : ∃K : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → ∃r∈repeats n,r≤hubCutoff n K := by
  obtain ⟨K,B,witness⟩ := hubCountWitness 0 0
  refine ⟨max K B,?_⟩
  intro n hn ten
  by_contra! far
  have none : exceptional n (hubCutoff n K) 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have inLocal := (mem_filter.mp hq).1
    have rq := (mem_filter.mp inLocal).1
    have small := (mem_filter.mp inLocal).2
    exact (not_lt_of_ge (small.trans (hubCutoff_mono n (le_max_left K B)))) (far q rq)
  have zero : exceptionalMass n (hubCutoff n K) 0≤0 := by
    unfold exceptionalMass
    rw [none,sum_empty]
  obtain ⟨r,hr,le⟩ := witness n hn ten zero
  have base : 2≤((hubEnds n).card-2+2).log2+2 := by omega
  have size : B≤hubCutoff n (max K B) :=
    ((Nat.lt_two_pow_self (n:=B)).le.trans (Nat.pow_le_pow_left base B)).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right K B))
  exact (not_lt_of_ge (le.trans size)) (far r hr)

#print axioms hubCountWitness
#print axioms leastRepeatedHubCount
end Erdos1052.RepeatedMassSieve.HubGap
