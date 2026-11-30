import LeastRepeatedMass1052

/-! Finiteness reduces to bounded reciprocal mass of the repeated odd primes
and finiteness for each fixed repeated odd prime. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

def BoundedMass : Prop := ∃H : ℝ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    (∑r∈repeats n,(r:ℝ)⁻¹)≤H

def FixedRepeatedFinite : Prop := ∀p : ℕ,p.Prime → p≠2 →
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ p^2∣n}.Finite

theorem finiteness_of_mass_and_fixed (hm : BoundedMass) (fixed : FixedRepeatedFinite) :
    type_of% @Erdos1052.erdos_1052 := by
  obtain ⟨H,cap⟩ := hm
  obtain ⟨B,bound⟩ := leastRepeatedBound H
  let P := (range (B+1)).filter (fun p : ℕ=>p.Prime ∧ p≠2)
  have fibres := P.finite_toSet.biUnion (fun p h=>fixed p (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  have small := (Set.finite_Iic 11).biUnion (fun k _=>finite_card_primeFactors k)
  apply (small.union fibres).subset
  intro n hn
  by_cases big : 10≤n.factorization 2
  · obtain ⟨p,hp,le⟩ := bound n hn big (cap n hn)
    obtain ⟨mem,odd,ne⟩ := mem_repeats.mp hp
    obtain ⟨prime,dv,nz⟩ := Nat.mem_primeFactors.mp mem
    have pos := Nat.Prime.factorization_pos_of_dvd prime nz dv
    have square := (prime.pow_dvd_iff_le_factorization nz).mpr (by omega : 2≤n.factorization p)
    exact Or.inr (Set.mem_biUnion (x:=p) (mem_filter.mpr ⟨mem_range.mpr (by omega),prime,odd⟩ : p∈P) ⟨hn,square⟩)
  · have count := card_primeFactors_le hn
    rw [←Nat.factorization_def n Nat.prime_two] at count
    exact Or.inl (Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩)

theorem finiteness_iff_mass_and_fixed :
    (type_of% @Erdos1052.erdos_1052) ↔ BoundedMass ∧ FixedRepeatedFinite := by
  constructor
  · intro finite
    have whole : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite := finite
    have bounded := (whole.image (fun n=>∑r∈repeats n,(r:ℝ)⁻¹)).bddAbove
    obtain ⟨H,upper⟩ := bounded
    refine ⟨⟨H,fun n hn=>upper (Set.mem_image_of_mem _ hn)⟩,?_⟩
    exact fun p _ _=>whole.subset (fun _ h=>h.1)
  · exact fun h=>finiteness_of_mass_and_fixed h.1 h.2

#print axioms finiteness_iff_mass_and_fixed
end Erdos1052.RepeatedMassSieve

