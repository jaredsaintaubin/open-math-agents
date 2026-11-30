import NineteenFreeBranches1052
import RepeatedCountWithoutNineteen1052

/-! Eight odd primes must each occur once if the least repeated odd prime is
sufficiently large and the repeated primes have bounded reciprocal mass. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052

def matchedCore : Finset ℕ := {3,5,7,19,31,223,607,3967}

theorem smallRepeated_or_matchedCore (H : ℝ) (D : ℕ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → (∑r∈repeats n,(r:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ matchedCore⊆simples n) := by
  obtain ⟨B₁,first⟩ := smallRepeated_or_nineteen H (max D 4)
  let c : ℚ := 199999999/100000000
  obtain ⟨B₂,weight⟩ := nearFreeUpper H (by norm_num [c] : 0<c) (by norm_num [c] : c<2)
  let B := max 65536 (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases small : ∃r∈repeats n,r≤B
  · exact Or.inl small
  right
  have hi (r : ℕ) (hr : r∈repeats n) : B<r := lt_of_not_ge (fun le=>small ⟨r,hr,le⟩)
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  have num : 65536≤B := le_max_left ..
  obtain ⟨dv,_,h3,h5,h19⟩ := (first n hn ha mass).resolve_left (by
    rintro ⟨r,hr,le⟩
    exact small ⟨r,hr,le.trans b1⟩)
  have dv16 : 16∣n.factorization 2 := (pow_dvd_pow 2 (le_max_right D 4)).trans dv
  have near := weight n hn (Nat.le_of_dvd (by omega) dv16) mass
    (fun r hr=>b2.trans_lt (hi r hr)) 65536 (by decide)
  obtain ⟨h7,h31,h223,h607,h3967⟩ := Nineteen.forcedPairs hn h3 h5 h19 (fun r hr=>num.trans_lt (hi r hr)) near
  refine ⟨(pow_dvd_pow 2 (le_max_left ..)).trans dv,?_⟩
  simpa only [matchedCore,insert_subset_iff,singleton_subset_iff] using
    And.intro h3 ⟨h5,h7,h19,h31,h223,h607,h3967⟩

theorem cardBoundOutsideCore (G : ℕ) : ∃C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    ¬ matchedCore⊆simples n → (∀r∈repeats n,(repeats n).card≤G*r) → (repeats n).card≤C := by
  obtain ⟨B,alts⟩ := smallRepeated_or_matchedCore G 0
  refine ⟨max 10 (G*B),?_⟩
  intro n hn missing h
  by_cases ten : 10≤n.factorization 2
  · rcases alts n hn ten (harmonic_of_card G h) with ⟨r,hr,le⟩|other
    · exact ((h r hr).trans (Nat.mul_le_mul_left G le)).trans (le_max_right ..)
    · exact (missing other.2).elim
  · have bound := card_repeats_add_card_hubEnds_le hn
    have : (repeats n).card≤10 := by omega
    exact this.trans (le_max_left ..)

#print axioms smallRepeated_or_matchedCore
#print axioms cardBoundOutsideCore
end Erdos1052.RepeatedMassSieve

