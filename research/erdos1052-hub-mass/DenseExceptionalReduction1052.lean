import ExceptionalLogSieve1052
import ComponentExchangeLocal1052

/-! Finiteness reduces to finitely many fixed-prime questions and a remaining
class with many very high exponents at polylogarithmically small odd primes. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

theorem exceptionalWitness (b : ℕ) (H : ℝ) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → exceptionalMass n (cutoff n K) b≤H → ∃r∈repeats n,r≤B :=
  witnessOfTail (fun n K=>exceptionalMass n (cutoff n K) b) H (fun _ pos=>simpleTailOfExceptional b H pos)

theorem highExponentDichotomy (b m : ℕ) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 →
    (∃r∈repeats n,r≤B) ∨ m<(exceptional n (cutoff n K) b).card := by
  obtain ⟨K,B,witness⟩ := exceptionalWitness b m
  refine ⟨K,B,?_⟩
  intro n hn ten
  by_cases few : (exceptional n (cutoff n K) b).card ≤ m
  · left
    apply witness n hn ten
    let E := exceptional n (cutoff n K) b
    have cap (p : ℕ) (hp : p∈E) : (p:ℝ)⁻¹≤1 := by
      have rp := (mem_filter.mp (mem_filter.mp hp).1).1
      have prime := Nat.prime_of_mem_primeFactors (mem_repeats.mp rp).1
      apply inv_le_one_of_one_le₀
      exact_mod_cast prime.one_le
    have sum := sum_le_sum cap
    change (∑q∈E,(q:ℝ)⁻¹)≤(m:ℝ)
    exact (by simpa using sum : (∑q∈E,(q:ℝ)⁻¹)≤E.card).trans (by exact_mod_cast few)
  · exact Or.inr (lt_of_not_ge few)

theorem finite_iff_dense_exceptional (b : ℕ) (H : ℝ) : ∃K B : ℕ,
    (type_of% @Erdos1052.erdos_1052) ↔
      (∀p≤B,p.Prime → p≠2 →
        {n : ℕ | Erdos1052.ComponentExchange.Irreducible n ∧ p^2∣n}.Finite) ∧
      {n : ℕ | Erdos1052.ComponentExchange.Irreducible n ∧ (∀r∈repeats n,B<r) ∧
        H<exceptionalMass n (cutoff n K) b}.Finite := by
  obtain ⟨K,B,witness⟩ := exceptionalWitness b H
  refine ⟨K,B,?_⟩
  rw [show (type_of% @Erdos1052.erdos_1052) ↔ {n : ℕ | Erdos1052.ComponentExchange.Irreducible n}.Finite
    from Erdos1052.ComponentExchange.finite_iff_irreducible]
  constructor
  · intro finite
    exact ⟨fun p _ _ _=>finite.subset (fun _ h=>h.1),finite.subset (fun _ h=>h.1)⟩
  · rintro ⟨fixed,dense⟩
    let P := (range (B+1)).filter (fun p : ℕ=>p.Prime ∧ p≠2)
    have fibers := P.finite_toSet.biUnion (fun p hp=>fixed p
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)) (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
    have small := (Set.finite_Iic 11).biUnion (fun k _=>finite_card_primeFactors k)
    apply (small.union (fibers.union dense)).subset
    intro n irr
    have hn := irr.1
    by_cases ten : 10≤n.factorization 2
    · right
      by_cases hit : ∃r∈repeats n,r≤B
      · left
        obtain ⟨r,hr,le⟩ := hit
        obtain ⟨mem,odd,ne⟩ := mem_repeats.mp hr
        obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
        have pos := prime.factorization_pos_of_dvd hn.2.ne' dv
        have inside : r∈P := mem_filter.mpr ⟨mem_range.mpr (by omega),prime,odd⟩
        exact Set.mem_biUnion inside ⟨irr,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      · right
        have high : ∀r∈repeats n,B<r := fun r hr=>lt_of_not_ge (fun h=>hit ⟨r,hr,h⟩)
        exact ⟨irr,high,lt_of_not_ge (fun bounded=>hit (witness n hn ten bounded))⟩
    · left
      have count := card_primeFactors_le hn
      rw [←Nat.factorization_def n Nat.prime_two] at count
      exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩

#print axioms exceptionalWitness
#print axioms highExponentDichotomy
#print axioms finite_iff_dense_exceptional
end Erdos1052.RepeatedMassSieve.HubGap

