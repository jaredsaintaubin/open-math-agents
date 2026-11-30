import HubMassLower1052

/-! The finiteness of the unitary perfect numbers reduces to the fixed repeated primes
and to a bound for the reciprocal sum of the tall primes at one level. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052

/-- For each level `b` and each bound `H`, the root target is equivalent to the fixed repeated
primes and the finiteness of the numbers with tall reciprocal sum more than `H`. -/
theorem finite_iff_tall_window (b : ℕ) (H : ℝ) : (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<∑q∈tall n b,(q:ℝ)⁻¹}.Finite := by
  obtain ⟨A,bound⟩ := tallMassLower b
  refine finiteIffOfWitness (fun n _=>∑q∈tall n b,(q:ℝ)⁻¹) H (K:=0)
    (B:=⌈Real.exp (A*(1+H))⌉₊) ?_
  intro n hn ten cap
  change (∑q∈tall n b,(q:ℝ)⁻¹)≤H at cap
  obtain ⟨r,hr,le⟩ := bound n hn ten
  refine ⟨r,hr,?_⟩
  have rp : (0:ℝ)<r := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
    exact_mod_cast this
  have an : (0:ℝ)≤A := by positivity
  have step : Real.log r≤A*(1+H) :=
    le.trans (mul_le_mul_of_nonneg_left (by linarith only [cap]) an)
  have size : (r:ℝ)≤Real.exp (A*(1+H)) := by
    rw [←Real.exp_log rp]
    exact Real.exp_le_exp.mpr step
  exact_mod_cast size.trans (Nat.le_ceil _)

/-- The root target holds if and only if the fixed repeated primes are finite classes and the
tall primes at some level have bounded reciprocal sum. -/
theorem finite_iff_fixed_and_tallBounded : (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    ∃b : ℕ,∃H : ℝ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → (∑q∈tall n b,(q:ℝ)⁻¹)≤H := by
  constructor
  · intro finite
    obtain ⟨⟨H,cap⟩,fixed⟩ := finiteness_iff_mass_and_fixed.mp finite
    refine ⟨fixed,0,H,fun n hn=>?_⟩
    rw [tall_zero]
    exact cap n hn
  · rintro ⟨fixed,b,H,cap⟩
    apply (finite_iff_tall_window b H).mpr
    refine ⟨fixed,?_⟩
    have empty : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<∑q∈tall n b,(q:ℝ)⁻¹}=∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨hn,large⟩
      exact (not_lt_of_ge (cap n hn)) large
    rw [empty]
    exact Set.finite_empty

#print axioms finite_iff_tall_window
#print axioms finite_iff_fixed_and_tallBounded
end Erdos1052.RepeatedMassSieve.HubGap
