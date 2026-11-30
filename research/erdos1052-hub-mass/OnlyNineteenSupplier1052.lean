import SeventyNineCover1052
import SeventyNineBranches1052

/-! In a family with bounded reciprocal mass of the repeated odd primes,
a simple supplier 79 for 5 forces a bounded repeated prime. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine

theorem smallRepeated_of_seventyNine (H : ℝ) : ∃ B : ℕ,∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 16≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    3∈simples n → 5∈simples n → 79∈simples n → ∃r∈repeats n,r≤B := by
  classical
  let T : ℝ := 100001/100000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos tp)
  refine ⟨max B 65536,?_⟩
  intro n hn ha mass h3 h5 h79
  by_contra! high
  have hi (r : ℕ) (hr : r∈repeats n) : 65536<r := (le_max_right ..).trans_lt (high r hr)
  have hc := cover hn h3 h5 h79 hi
  have listEq : rows.map Row.p=primes16 := by decide +kernel
  rw [←listEq] at hc
  have head := finiteBound hn h3 h5 h79 hi hc
  let S := windowHead n 65536
  let core := (∏q∈S,(1+1/(q:ℚ)))*pathWeight 65536^S.card*
    (((65536:ℚ)+1)/((65536:ℚ)-3))
  have hcBound : core*(65537/65536)≤19999/10000 := by
    simpa only [upperValue,Finset.toList_toFinset,adjusted,prod_mul_distrib,prod_const,core,S,
      Nat.cast_ofNat] using head
  have win : (∏p∈simples n,(1+1/(p:ℚ)))≤core*(∏q∈hubEnds n,pathWeight q) :=
    simpleWindowProduct hn (by decide)
  have hubpos : (0:ℚ)≤∏q∈hubEnds n,pathWeight q := hub_nonneg n
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 65537/65536 :=
    (binary_le (m:=16) ha).trans_eq (by norm_num)
  have sb := mul_le_mul bin win (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  let R := (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p))
  have non : 0≤R := prod_nonneg (fun _ _=>by positivity)
  have ub := cap n hn mass (fun r hr=>(le_max_left ..).trans_lt (high r hr))
  rw [Real.exp_log (by linarith : 0<T)] at ub
  have rational : R*(∏q∈hubEnds n,pathWeight q) ≤ 100001/100000 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    dsimp only [R,pathWeight]
    push_cast
    exact ub
  have lb := mul_le_mul_of_nonneg_left sb non
  have left := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcBound hubpos) non
  have ub' := mul_le_mul_of_nonneg_left rational (by norm_num : (0:ℚ)≤19999/10000)
  dsimp only [R] at non lb left ub'
  linarith only [full,lb,left,ub']

theorem smallRepeated_or_nineteen (H : ℝ) (D : ℕ) : ∃ B : ℕ,∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ 19∈simples n) := by
  obtain ⟨B₁,alts⟩ := smallRepeated_or_twoSuppliers H (max D 4)
  obtain ⟨B₂,cap⟩ := smallRepeated_of_seventyNine H
  refine ⟨max B₁ B₂,?_⟩
  intro n hn ha mass
  rcases alts n hn ha mass with ⟨r,hr,le⟩|⟨dv,four,h3,h5,hs⟩
  · exact Or.inl ⟨r,hr,le.trans (le_max_left ..)⟩
  have d : 2^D∣n.factorization 2 := (pow_dvd_pow 2 (le_max_left ..)).trans dv
  rcases hs with h19|h79
  · exact Or.inr ⟨d,four,h3,h5,h19⟩
  have dv16 : 16∣n.factorization 2 := (pow_dvd_pow 2 (le_max_right D 4)).trans dv
  obtain ⟨r,hr,le⟩ := cap n hn (Nat.le_of_dvd (by omega) dv16) mass h3 h5 h79
  exact Or.inl ⟨r,hr,le.trans (le_max_right ..)⟩

#print axioms smallRepeated_of_seventyNine
#print axioms smallRepeated_or_nineteen
end Erdos1052.RepeatedMassSieve

