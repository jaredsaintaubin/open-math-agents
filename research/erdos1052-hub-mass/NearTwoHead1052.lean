import SimpleSupportCertificate1052

/-! At bounded repeated-prime mass, every finite search window must have an
upper product close to two if the least repeated prime is large enough. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine

theorem nearTwoHead (H : ℝ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    16≤n.factorization 2 → (∑p∈repeats n,(p:ℝ)⁻¹)≤H → (∀r∈repeats n,B<r) →
    ∀X : ℕ,4≤X → 19999/10000 < upperValue X (windowHead n X).toList := by
  classical
  let T : ℝ := 100001/100000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos tp)
  refine ⟨B,?_⟩
  intro n hn ha mass high X xp
  by_contra! head
  let S := windowHead n X
  let core := (∏q∈S,(1+1/(q:ℚ)))*pathWeight X^S.card*
    (((X:ℚ)+1)/((X:ℚ)-3))
  have hcBound : core*(65537/65536)≤19999/10000 := by
    simpa only [upperValue,Finset.toList_toFinset,adjusted,prod_mul_distrib,prod_const,core,S,
      Nat.cast_ofNat] using head
  have win : (∏p∈simples n,(1+1/(p:ℚ)))≤core*(∏q∈hubEnds n,pathWeight q) :=
    simpleWindowProduct hn xp
  have hubpos : (0:ℚ)≤∏q∈hubEnds n,pathWeight q := hub_nonneg n
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 65537/65536 :=
    (binary_le (m:=16) ha).trans_eq (by norm_num)
  have sb := mul_le_mul bin win (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  let R := (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p))
  have non : 0≤R := prod_nonneg (fun _ _=>by positivity)
  have ub := cap n hn mass high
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

#print axioms nearTwoHead
end Erdos1052.RepeatedMassSieve

