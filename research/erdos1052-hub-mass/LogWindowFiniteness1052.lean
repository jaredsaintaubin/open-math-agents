import LocalWindowMass1052
import HarmonicFiniteness1052

/-! At one fixed power of the logarithm of the binary exponent, sufficiently
small repeated-prime reciprocal mass forces an absolutely bounded repeated prime.
The power and the bound depend on the permitted mass. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

def cutoff (n K : ℕ) := ((n.factorization 2+2).log2+2)^K

theorem witnessFromHubs (score : ℕ→ℕ→ℝ) (H : ℝ)
    (tailFor : ∀ε : ℝ,0<ε → ∃K A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      score n K≤H → (∀p∈hubEnds n,A<p) → mass (hubEnds n)≤ε) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → score n K≤H → ∃r∈repeats n,r≤B := by
  let δ := Real.log (1+1/10^25)
  have eps : 0<δ := Real.log_pos (by norm_num)
  obtain ⟨K,A,tail⟩ := tailFor (δ/8) (by positivity)
  obtain ⟨M,large⟩ := exists_nat_gt (4/δ)
  have mp : (0:ℝ)<M := lt_trans (by positivity : 0<4/δ) large
  have mn : 0<M := by exact_mod_cast mp
  have first : 2/(M:ℝ)≤δ/2 := by
    have size := (div_lt_iff₀ eps).mp large
    rw [div_le_iff₀ mp]
    linarith only [size]
  obtain ⟨B,cert⟩ := gap_leastRepeatedBound
  refine ⟨K,max B (max (A+1) M),?_⟩
  intro n hn ten cap
  by_contra! high
  have sq := SquareDivisorTail.reciprocalSquares mn (repeats n) (fun p hp=>
    ((le_max_right (A+1) M).trans (le_max_right B _)).trans (high p hp).le)
  have hub := tail n hn cap (by
    intro p hp
    have top := high (lop p) (mem_filter.mp hp).2
    have low := Nat.le_of_dvd (by omega : 0<p+1) (lop_spec p).1
    omega)
  have near : Close n := by
    apply (contribution_le_exp hn).trans
    apply le_trans (Real.exp_le_exp.mpr (show _≤δ by linarith only [sq.trans first,hub]))
    exact (Real.exp_log (by norm_num : (0:ℝ)<1+1/10^25)).le
  obtain ⟨p,hp,small⟩ := cert n hn ten near
  exact (not_lt_of_ge (le_max_left B _)) (lt_of_lt_of_le (high p hp) small)

theorem witnessOfTail (score : ℕ→ℕ→ℝ) (H : ℝ)
    (tailFor : ∀ε : ℝ,0<ε → ∃K A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      score n K≤H → ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p) → mass W≤ε) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → score n K≤H → ∃r∈repeats n,r≤B := by
  apply witnessFromHubs score H
  intro ε ep
  obtain ⟨K,A,tail⟩ := tailFor ε ep
  exact ⟨K,A,fun n hn w h=>tail n hn w (hubEnds n) (filter_subset ..) h⟩

theorem finiteIffOfWitness (score : ℕ→ℕ→ℝ) (H : ℝ) {K B : ℕ}
    (first : ∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 → score n K≤H → ∃r∈repeats n,r≤B) : (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<score n K}.Finite := by
  constructor
  · intro whole
    have finite : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite := whole
    exact ⟨fun p _ _=>finite.subset (fun _ hn=>hn.1),finite.subset (fun _ hn=>hn.1)⟩
  · rintro ⟨fixed,dense⟩
    let P := (range (B+1)).filter (fun p : ℕ=>p.Prime ∧ p≠2)
    have fibers := P.finite_toSet.biUnion (fun p hp=>fixed p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
    have small := (Set.finite_Iic 11).biUnion (fun k _=>finite_card_primeFactors k)
    apply (dense.union (small.union fibers)).subset
    intro n hn
    by_cases large : H<score n K
    · exact Or.inl ⟨hn,large⟩
    right
    by_cases ten : 10≤n.factorization 2
    · right
      obtain ⟨r,hr,le⟩ := first n hn ten (le_of_not_gt large)
      obtain ⟨mem,odd,ne⟩ := mem_repeats.mp hr
      obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
      have pos := pr.factorization_pos_of_dvd hn.2.ne' dvd
      have rep : r^2∣n := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
      have inside : r∈P := mem_filter.mpr ⟨mem_range.mpr (by omega),pr,odd⟩
      exact Set.mem_biUnion inside ⟨hn,rep⟩
    · left
      have count := card_primeFactors_le hn
      rw [←Nat.factorization_def n Nat.prime_two] at count
      exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩

theorem localWitness (H : ℝ) : ∃K B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → localMass n (cutoff n K)≤H → ∃r∈repeats n,r≤B :=
  witnessOfTail (fun n K=>localMass n (cutoff n K)) H (fun _ he=>simpleTailOfLocal H he)

theorem finite_iff_log_window (H : ℝ) : ∃K : ℕ, (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<localMass n (cutoff n K)}.Finite := by
  obtain ⟨K,B,first⟩ := localWitness H
  exact ⟨K,finiteIffOfWitness (fun n K=>localMass n (cutoff n K)) H first⟩

#print axioms localWitness
#print axioms finite_iff_log_window
end Erdos1052.RepeatedMassSieve.HubGap

