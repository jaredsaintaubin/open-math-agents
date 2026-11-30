import OddExponentSieve1052

/-! The finiteness of the unitary perfect numbers reduces to the fixed repeated primes and
to a bound for the reciprocal sum of the tall primes with even exponent at one level. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052

/-- The root target holds if and only if the fixed repeated primes are finite classes and the
tall primes with even exponent at some level have bounded reciprocal sum. -/
theorem finite_iff_fixed_and_evenTallBounded : (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    ∃b : ℕ,∃H : ℝ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → (∑q∈tallEven n b,(q:ℝ)⁻¹)≤H := by
  constructor
  · intro finite
    obtain ⟨⟨H,cap⟩,fixed⟩ := finiteness_iff_mass_and_fixed.mp finite
    refine ⟨fixed,0,H,fun n hn=>?_⟩
    have sub : tallEven n 0⊆repeats n := (filter_subset _ _).trans (tall_subset_repeats n 0)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans (cap n hn)
  · rintro ⟨fixed,b,H,cap⟩
    obtain ⟨A,bound⟩ := evenTallMass
    have first : ∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
        (fun n (_ : ℕ)=>∑q∈tallEven n b,(q:ℝ)⁻¹) n 0≤H →
        ∃r∈repeats n,r≤⌈Real.exp (A*(1+Real.log ((b:ℝ)+2))*(1+H))⌉₊ := by
      intro n hn ten small
      change (∑q∈tallEven n b,(q:ℝ)⁻¹)≤H at small
      obtain ⟨r,hr,le⟩ := bound b n hn ten
      refine ⟨r,hr,?_⟩
      have rp : (0:ℝ)<r := by
        have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
        exact_mod_cast this
      have lb : 0≤Real.log ((b:ℝ)+2) := Real.log_nonneg (by
        have : (0:ℝ)≤(b:ℝ) := by positivity
        linarith only [this])
      have an : (0:ℝ)≤A*(1+Real.log ((b:ℝ)+2)) := by positivity
      have step : Real.log r≤A*(1+Real.log ((b:ℝ)+2))*(1+H) :=
        le.trans (mul_le_mul_of_nonneg_left (by linarith only [small]) an)
      have size : (r:ℝ)≤Real.exp (A*(1+Real.log ((b:ℝ)+2))*(1+H)) := by
        rw [←Real.exp_log rp]
        exact Real.exp_le_exp.mpr step
      exact_mod_cast size.trans (Nat.le_ceil _)
    apply (finiteIffOfWitness (fun n _=>∑q∈tallEven n b,(q:ℝ)⁻¹) H (K:=0) first).mpr
    refine ⟨fixed,?_⟩
    have empty : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<∑q∈tallEven n b,(q:ℝ)⁻¹}=∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨hn,large⟩
      exact (not_lt_of_ge (cap n hn)) large
    rw [empty]
    exact Set.finite_empty

#print axioms finite_iff_fixed_and_evenTallBounded
end Erdos1052.RepeatedMassSieve.HubGap
