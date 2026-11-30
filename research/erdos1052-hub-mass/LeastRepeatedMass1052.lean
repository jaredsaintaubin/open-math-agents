import DyadicLayer121052
import DyadicLayer131052
import DyadicLayer141052
import DyadicLayer151052
import DyadicLayer161052
import DyadicLayer171052
import DyadicLayer181052
import DyadicLayer191052
import DyadicLayer201052
import DyadicLayer211052
import DyadicLayer221052
import DyadicLayer231052
import DyadicLayer241052
import DyadicLayer251052
import DyadicLayer261052
import DyadicLayer271052
import DyadicLayer281052
import DyadicLayer291052
import DyadicLayer301052
import DyadicLayer311052
import DyadicLayer321052
import DyadicLayer331052
import DyadicLayer341052
import DyadicLayer351052
import DyadicLayer361052
import DyadicLayer371052
import DyadicLayer381052
import InitialDyadicHead1052

/-! A bound on the sum of reciprocals of repeated odd primes forces a bounded
repeated prime for every unitary perfect number with binary exponent at least ten. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 _root_.Erdos1052.RepeatedMassSieve.Dyadic

theorem leastRepeatedBound (H : ℝ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → (∑r∈repeats n,(r:ℝ)⁻¹)≤H → ∃r∈repeats n,r≤B := by
  obtain ⟨B₁,forced⟩ := smallRepeated_or_matchedCore H 7
  obtain ⟨B₂,window⟩ := dyadicNecessary H
  let B := max (2^39) (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_contra! high
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  have big : 2^39≤B := le_max_left ..
  obtain ⟨dv,core⟩ := (forced n hn ha mass).resolve_left (by
    rintro ⟨r,hr,le⟩
    exact (not_lt_of_ge (le.trans b1)) (high r hr))
  have exp : 128≤n.factorization 2 := Nat.le_of_dvd (by omega) dv
  have near := window n hn exp mass (fun r hr=>b2.trans_lt (high r hr))
  have hi (j : ℕ) (le : j≤39) (r : ℕ) (hr : r∈repeats n) : 2^j<r :=
    ((Nat.pow_le_pow_right (by decide : 0<2) le).trans big).trans_lt (high r hr)
  have h12 : hit n 4096 heads12 := ⟨[3,5,7,19,31,223,607,3967],by decide,
    (by decide : [3,5,7,19,31,223,607,3967].toFinset=matchedCore).trans (firstWindow hn core).symm⟩
  have h13 := layer12 hn (hi 12 (by decide)) (near 13 (by decide)) h12
  have h14 := layer13 hn (hi 13 (by decide)) (near 14 (by decide)) h13
  have h15 := layer14 hn (hi 14 (by decide)) (near 15 (by decide)) h14
  have h16 := layer15 hn (hi 15 (by decide)) (near 16 (by decide)) h15
  have h17 := layer16 hn (hi 16 (by decide)) (near 17 (by decide)) h16
  have h18 := layer17 hn (hi 17 (by decide)) (near 18 (by decide)) h17
  have h19 := layer18 hn (hi 18 (by decide)) (near 19 (by decide)) h18
  have h20 := layer19 hn (hi 19 (by decide)) (near 20 (by decide)) h19
  have h21 := layer20 hn (hi 20 (by decide)) (near 21 (by decide)) h20
  have h22 := layer21 hn (hi 21 (by decide)) (near 22 (by decide)) h21
  have h23 := layer22 hn (hi 22 (by decide)) (near 23 (by decide)) h22
  have h24 := layer23 hn (hi 23 (by decide)) (near 24 (by decide)) h23
  have h25 := layer24 hn (hi 24 (by decide)) (near 25 (by decide)) h24
  have h26 := layer25 hn (hi 25 (by decide)) (near 26 (by decide)) h25
  have h27 := layer26 hn (hi 26 (by decide)) (near 27 (by decide)) h26
  have h28 := layer27 hn (hi 27 (by decide)) (near 28 (by decide)) h27
  have h29 := layer28 hn (hi 28 (by decide)) (near 29 (by decide)) h28
  have h30 := layer29 hn (hi 29 (by decide)) (near 30 (by decide)) h29
  have h31 := layer30 hn (hi 30 (by decide)) (near 31 (by decide)) h30
  have h32 := layer31 hn (hi 31 (by decide)) (near 32 (by decide)) h31
  have h33 := layer32 hn (hi 32 (by decide)) (near 33 (by decide)) h32
  have h34 := layer33 hn (hi 33 (by decide)) (near 34 (by decide)) h33
  have h35 := layer34 hn (hi 34 (by decide)) (near 35 (by decide)) h34
  have h36 := layer35 hn (hi 35 (by decide)) (near 36 (by decide)) h35
  have h37 := layer36 hn (hi 36 (by decide)) (near 37 (by decide)) h36
  have h38 := layer37 hn (hi 37 (by decide)) (near 38 (by decide)) h37
  have h39 := layer38 hn (hi 38 (by decide)) (near 39 (by decide)) h38
  obtain ⟨s,mem,_⟩ := h39
  exact List.not_mem_nil mem

theorem repeatedCardBound (G : ℕ) : ∃C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    (∀r∈repeats n,(repeats n).card≤G*r) → (repeats n).card≤C := by
  obtain ⟨B,first⟩ := leastRepeatedBound G
  refine ⟨max 10 (G*B),?_⟩
  intro n hn h
  by_cases ten : 10≤n.factorization 2
  · obtain ⟨r,hr,le⟩ := first n hn ten (harmonic_of_card G h)
    exact ((h r hr).trans (Nat.mul_le_mul_left G le)).trans (le_max_right ..)
  · have count := card_repeats_add_card_hubEnds_le hn
    have : (repeats n).card≤10 := by omega
    exact this.trans (le_max_left ..)

theorem admissibleCardBound : ∃C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    ∀S : Finset ℕ,(∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀r∈S,S.card≤r) → S.card≤C := by
  obtain ⟨C,bound⟩ := repeatedCardBound 1
  refine ⟨C,?_⟩
  intro n hn S hs least
  have eq := repeats_eq_set hn S hs
  simpa only [eq] using bound n hn (by simpa only [eq,one_mul] using least)

#print axioms leastRepeatedBound
#print axioms repeatedCardBound
#print axioms admissibleCardBound
end Erdos1052.RepeatedMassSieve

