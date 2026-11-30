import RepeatedFermatLimit1052

/-! If all repeated odd primes are large at bounded reciprocal mass, the
simple supplier of 5 must belong to an absolute finite interval. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052

private def loss : ℚ := 601/599

theorem fivePathWeight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3∈simples n) (h5 : 5∈simples n)
    (u : ℚ) (lo : 1≤u) (hi : u≤5/4)
    (weight : ∀p∈simples n,5∣p+1 → ((p:ℚ)+1)/((p:ℚ)-1)≤u) :
    (∏p∈simples n,(1+1/(p:ℚ)))≤
      (8/5*u*w7 n*w31 n*w127 n)*(2048/2047)*∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1) := by
  classical
  let β := fun p : ℕ=>if p=3 then (8/5:ℚ)*u else if p=5 then (6/5:ℚ)*u else ((p:ℚ)+1)/((p:ℚ)-1)
  have b3 : β 3=(8/5:ℚ)*u := by simp [β]
  have b5 : β 5=(6/5:ℚ)*u := by norm_num [β]
  have bd (p : ℕ) (n3 : p≠3) (n5 : p≠5) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by simp [β,n3,n5]
  have hB (p : ℕ) (hp : p∈simples n) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases a : p=3
    · subst p; rw [b3]; constructor <;> norm_num <;> linarith only [lo,hi]
    by_cases b : p=5
    · subst p; rw [b5]; constructor <;> norm_num <;> linarith only [lo,hi]
    rw [bd p a b]
    exact ⟨one_add_le_B (simple_prime hp).1.two_le,le_rfl⟩
  have bound := chain_refine hn β hB (fun p hp _ ne=>by
    by_cases e3 : lop p=3
    · have eq : p=5 := simple_parent_unique hn h3 hp h5 (e3 ▸ (lop_spec p).1) (by decide)
      rw [e3,eq,b3,b5]
      norm_num
      linarith only [lo,hi]
    by_cases e5 : lop p=5
    · have dv : 5∣p+1 := e5 ▸ (lop_spec p).1
      have ne3 : p≠3 := by rintro rfl; norm_num at dv
      have ne5 : p≠5 := by rintro rfl; norm_num at dv
      rw [e5,b5,bd p ne3 ne5]
      have le := weight p hp dv
      norm_num only [Nat.cast_ofNat]
      linarith only [le]
    exact (ne (bd _ e3 e5)).elim) (fun c hc=>bd c (by omega) (by omega)) (by rw [b3]; norm_num; linarith only [lo,hi])
  rw [b3] at bound
  exact bound

theorem largeFiveSupplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3∈simples n) (h5 : 5∈simples n)
    (far : ∀p∈simples n,5∣p+1 → 600≤p) :
    (∏p∈simples n,(1+1/(p:ℚ)))≤(loss*kTwo)*∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1) := by
  have bound := fivePathWeight hn h3 h5 loss (by norm_num [loss]) (by norm_num [loss]) (by
    intro p hp dv
    have ge : (600:ℚ)≤p := by exact_mod_cast far p hp dv
    have den : 0<(p:ℚ)-1 := by linarith
    unfold loss
    field_simp
    linarith only [ge])
  have old := two_mod_four_numeric hn h3 h5
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (hub_nonneg n)
  have pos : 0≤loss := by norm_num [loss]
  linarith only [mul_le_mul_of_nonneg_left old pos]

theorem smallRepeated_or_smallSupplier (H : ℝ) :
    ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨
    (4∣n.factorization 2 ∧ 3∈simples n ∧ 5∈simples n ∧ ∃s∈simples n,s<600 ∧ 5∣s+1) := by
  classical
  obtain ⟨B₁,chain⟩ := smallRepeated_or_chain H
  let T : ℝ := 10001/10000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B₂,mass⟩ := productsNearOne H (Real.log_pos tp)
  refine ⟨max B₁ B₂,?_⟩
  intro n hn ha harm
  by_cases small : ∃r∈repeats n,r ≤ max B₁ B₂
  · exact Or.inl small
  right
  obtain ⟨four,h3,h5,_⟩ := (chain n hn ha harm).resolve_left (by
    rintro ⟨r,hr,le⟩
    exact small ⟨r,hr,le.trans (le_max_left ..)⟩)
  refine ⟨four,h3,h5,?_⟩
  by_contra! far
  have far' (p : ℕ) (hp : p∈simples n) (dv : 5∣p+1) : 600≤p := by
    by_contra! h
    exact far p hp h dv
  have ub := mass n hn harm (fun r hr=>lt_of_not_ge (fun le=>small ⟨r,hr,le.trans (le_max_right ..)⟩))
  rw [Real.exp_log (by linarith : 0<T)] at ub
  have rational : (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1)) ≤ 10001/10000 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact ub
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 4097/4096 :=
    (binary_le (m:=12) (by omega : 12≤n.factorization 2)).trans_eq (by norm_num)
  have base := mul_le_mul bin (largeFiveSupplier hn h3 h5 far')
    (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  have non : (0:ℚ)≤∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p) := prod_nonneg (fun _ _=>by positivity)
  have val : (4097/4096:ℚ)*(loss*kTwo)*(10001/10000)<2 := by norm_num [loss,kTwo,W7]
  have cp : (0:ℚ)≤4097/4096*(loss*kTwo) := by norm_num [loss,kTwo,W7]
  linarith only [full,mul_le_mul_of_nonneg_left base non,mul_le_mul_of_nonneg_left rational cp,val]

#print axioms largeFiveSupplier
#print axioms smallRepeated_or_smallSupplier
end Erdos1052.RepeatedMassSieve
