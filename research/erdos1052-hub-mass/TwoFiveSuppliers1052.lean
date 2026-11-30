import FiveSupplierCases1052

/-! A supplier of 5 equal to 139 consumes the unique place at 7. This
rules it out when the least repeated odd prime escapes at bounded mass. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052

private theorem exclude139 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 10≤n.factorization 2)
    (h3 : 3∈simples n) (h5 : 5∈simples n) (h7 : 7∈simples n) (h139 : 139∈simples n)
    (small : (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1001/1000) : False := by
  have no13 : 13∉simples n := fun h=>by
    have eq : 13=139 := simple_parent_unique hn h7 h h139 (by decide) (by decide)
    omega
  have w := fivePathWeight hn h3 h5 (140/138) (by norm_num) (by norm_num) (by
    intro p hp dv
    have eq : p=139 := simple_parent_unique hn h5 hp h139 dv (by decide)
    rw [eq]
    norm_num)
  rw [show w7 n = 8/7*(182/180) by simp [w7,h7,no13]] at w
  let C : ℚ := (8/5*(140/138)*(8/7*(182/180))*W31*W127)*(2048/2047)
  have wy : ∏p∈simples n,(1+1/(p:ℚ)) ≤ C*∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1) := by
    apply w.trans (mul_le_mul_of_nonneg_right _ (hub_nonneg n))
    dsimp only [C]
    gcongr
    · linarith only [one_le_w127 n]
    · norm_num [W31]
    · exact w31_le n
    · exact w127_le n
  have base := binary_simple_product_le ha C wy
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  have non : (0:ℚ)≤∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p) := prod_nonneg (fun _ _=>by positivity)
  have val : (1025/1024:ℚ)*C*(1001/1000)<2 := by norm_num [C,W31,W127]
  have pos : (0:ℚ)≤1025/1024*C := by norm_num [C,W31,W127]
  linarith only [full,mul_le_mul_of_nonneg_left base non,mul_le_mul_of_nonneg_left small pos,val]

theorem smallRepeated_or_twoSuppliers (H : ℝ) (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ (19∈simples n ∨ 79∈simples n)) := by
  obtain ⟨B₁,alts⟩ := smallRepeated_or_threeSuppliers H D
  let T : ℝ := 1001/1000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B₂,cap⟩ := productsNearOne H (Real.log_pos tp)
  let B := max 7 (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases small : ∃r∈repeats n,r≤B
  · exact Or.inl small
  have hi (r : ℕ) (hr : r∈repeats n) : B<r := lt_of_not_ge (fun le=>small ⟨r,hr,le⟩)
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨power,four,h3,h5,h⟩ := (alts n hn ha mass).resolve_left (by
    rintro ⟨r,hr,le⟩
    exact small ⟨r,hr,le.trans b1⟩)
  refine Or.inr ⟨power,four,h3,h5,?_⟩
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  have sev := odd_prime_mem hn (by decide : Nat.Prime 7) (by decide)
    ((by decide : 7∣139+1).trans (simple_succ_dvd hn h))
  have h7 : 7∈simples n := by
    refine mem_simples.mpr ⟨sev,by decide,?_⟩
    by_contra ne
    exact small ⟨7,mem_repeats.mpr ⟨sev,by decide,ne⟩,le_max_left ..⟩
  have ub := cap n hn mass (fun r hr=>b2.trans_lt (hi r hr))
  rw [Real.exp_log (by linarith : 0<T)] at ub
  apply (exclude139 hn ha h3 h5 h7 h _).elim
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ub

#print axioms smallRepeated_or_twoSuppliers
end Erdos1052.RepeatedMassSieve
