import NearTwoHead1052

/-! Bound the small-prime contribution after removing every recipient known
to have a supplier inside the search interval. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine

def freeUpper (X : ℕ) (S F : Finset ℕ) : ℚ :=
  (∏q∈S,(1+1/(q:ℚ)))*pathWeight X^F.card*(((X:ℚ)+1)/((X:ℚ)-3))*(65537/65536)

def possibleFree (pool must : List ℕ) := pool.filter (fun q=>must.all (fun p=>decide (¬q∣p+1)))

theorem freeHeadBound {n X : ℕ} (xp : 4≤X) (pool must : List ℕ) (hc : Covers n X pool)
    (lower : ∀p∈must,p∈windowHead n X) :
    let S := windowHead n X
    freeUpper X S (freeHead S) ≤ freeUpper X pool.toFinset (possibleFree pool must).toFinset := by
  let S := windowHead n X
  have sub : S⊆pool.toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (hc q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
  have incl : freeHead S ⊆ (possibleFree pool must).toFinset := by
    intro q hq
    obtain ⟨sm,nos⟩ := mem_filter.mp hq
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub sm),
      List.all_eq_true.mpr (fun p hp=>decide_eq_true (nos p (lower p hp)))⟩)
  have wp := prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ=>1+1/(q:ℚ)) sub
    (fun _ _=>by positivity) (fun q _ _=>by linarith [show (0:ℚ)≤1/(q:ℚ) by positivity])
  have den : (0:ℚ)<(X:ℚ)-1 := by exact_mod_cast (by omega : 0<(X:ℤ)-1)
  have pat : 1≤pathWeight X := (le_div_iff₀ den).mpr (by linarith)
  have mer : (0:ℚ)≤((X:ℚ)+1)/((X:ℚ)-3) := div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(X:ℤ)-3))
  have cp := pow_le_pow_right₀ pat (card_le_card incl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul wp cp
    (pow_nonneg (zero_le_one.trans pat) _) (prod_nonneg (fun _ _=>by positivity))) mer) (by norm_num)

theorem nearFreeUpper (H : ℝ) {c : ℚ} (cp : 0<c) (ct : c<2) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 16≤n.factorization 2 → (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∀r∈repeats n,B<r) → ∀X : ℕ,4≤X →
    c < freeUpper X (windowHead n X) (freeHead (windowHead n X)) := by
  classical
  let t : ℚ := (1+2/c)/2
  have top : 1<t := by dsimp [t]; have : (1:ℚ)<2/c := (lt_div_iff₀ cp).mpr (by simpa using ct); linarith
  have lt : c*t<2 := by dsimp [t]; field_simp; linarith
  have tp : (1:ℝ)<(t:ℝ) := by exact_mod_cast top
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos tp)
  refine ⟨B,?_⟩
  intro n hn ha mass high X xp
  by_contra! head
  let S := windowHead n X
  let core := (∏q∈S,(1+1/(q:ℚ)))*pathWeight X^(freeHead S).card*(((X:ℚ)+1)/((X:ℚ)-3))
  have hcBound : core*(65537/65536)≤c := head
  have win : (∏p∈simples n,(1+1/(p:ℚ)))≤core*(∏q∈hubEnds n,pathWeight q) :=
    simpleWindowProductFree hn xp xp (fun _ _ gt _=>gt.le)
  have hubpos : (0:ℚ)≤∏q∈hubEnds n,pathWeight q := hub_nonneg n
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 65537/65536 :=
    (binary_le (m:=16) ha).trans_eq (by norm_num)
  have sb := mul_le_mul bin win (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  let R := (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p))
  have non : 0≤R := prod_nonneg (fun _ _=>by positivity)
  have ub := cap n hn mass high
  rw [Real.exp_log (by linarith : (0:ℝ)<(t:ℝ))] at ub
  have rational : R*(∏q∈hubEnds n,pathWeight q) ≤ t := by
    apply (Rat.cast_le (K:=ℝ)).mp
    dsimp only [R,pathWeight]
    push_cast
    exact ub
  have lb := mul_le_mul_of_nonneg_left sb non
  have left := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcBound hubpos) non
  have ub' := mul_le_mul_of_nonneg_left rational cp.le
  dsimp only [R] at non lb left ub'
  linarith only [full,lb,left,ub',lt]

#print axioms freeHeadBound
#print axioms nearFreeUpper
end Erdos1052.RepeatedMassSieve

