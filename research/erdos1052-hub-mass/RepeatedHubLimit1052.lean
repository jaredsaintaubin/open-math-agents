import RepeatedMassSieve1052
import SquareDivisorTail1052
import FableTwoModFour1052

/-! With bounded harmonic mass of repeated bases, the product over
repeated components and their simple hub ends approaches one uniformly
when the least repeated odd prime tends to infinity. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052

theorem productsNearOne (H : ℝ) {δ : ℝ} (pos : 0<δ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∀p∈repeats n,B<p) →
    (∏p∈repeats n,(1+1/(p:ℝ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1)) ≤ Real.exp δ := by
  obtain ⟨A,tail⟩ := simpleTail H (by positivity : 0<δ/8)
  obtain ⟨M,mg⟩ := exists_nat_gt (4/δ)
  have mp : 0<M := by exact_mod_cast (show (0:ℝ)<M from (by positivity : 0<4/δ).trans mg)
  have Mpos : 0<(M:ℝ) := by exact_mod_cast mp
  have ml := (div_lt_iff₀ pos).mp mg
  have lim : 2/(M:ℝ)≤δ/2 := (div_le_iff₀ Mpos).mpr (by linarith only [ml])
  refine ⟨max (A+1) M,?_⟩
  intro n hn harm high
  have rst := SquareDivisorTail.reciprocalSquares mp (repeats n) (fun p hp=>
    ((le_max_right ..).trans_lt (high p hp)).le)
  have ends := tail n hn harm (hubEnds n) (filter_subset ..) (by
    intro q hq
    have r := (mem_filter.mp hq).2
    have big := (le_max_left ..).trans_lt (high (lop q) r)
    have dv := Nat.le_of_dvd (by omega : 0<q+1) (lop_spec q).1
    omega)
  have repeatProduct : (∏p∈repeats n,(1+1/(p:ℝ)^n.factorization p)) ≤
      Real.exp (∑p∈repeats n,1/(p:ℝ)^2) := by
    apply (prod_le_prod (g:=fun p : ℕ=>1+1/(p:ℝ)^2) (fun _ _=>by positivity) ?_).trans
      (Real.prod_one_add_le_exp_sum _ (fun _=>by positivity))
    intro p hp
    obtain ⟨pm,_,ne⟩ := mem_repeats.mp hp
    have prime := Nat.prime_of_mem_primeFactors pm
    have ep := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have pp : (1:ℝ)≤p := by exact_mod_cast prime.one_le
    have pl : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have pw := pow_le_pow_right₀ pp (show 2≤n.factorization p by omega)
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) pw) 1
  have q3 (q : ℕ) (hq : q∈hubEnds n) : (3:ℝ)≤q := by
    obtain ⟨pr,odd⟩ := simple_prime (mem_filter.mp hq).1
    exact_mod_cast (show 3≤q by have := pr.two_le; omega)
  have hubProduct : (∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1)) ≤
      Real.exp (∑q∈hubEnds n,4*((q:ℝ)+1)⁻¹) := by
    apply (prod_le_prod (g:=fun q : ℕ=>1+4*((q:ℝ)+1)⁻¹)
      (fun q hq=>div_nonneg (by positivity) (by linarith only [q3 q hq])) ?_).trans
      (Real.prod_one_add_le_exp_sum _ (fun q=>by positivity))
    intro q hq
    have ge := q3 q hq
    have pos₁ : 0<(q:ℝ)-1 := by linarith
    have pos₂ : 0<(q:ℝ)+1 := by positivity
    field_simp
    nlinarith
  rw [←mul_sum] at hubProduct
  have hubsNon : (0:ℝ)≤∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1) :=
    prod_nonneg (fun q hq=>div_nonneg (by positivity) (by linarith only [q3 q hq]))
  apply (mul_le_mul repeatProduct hubProduct hubsNon (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [ends,rst,lim]

theorem smallRepeated_of_two_mod_four (H : ℝ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 → n.factorization 2%4=2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H → ∃r∈repeats n,r≤B := by
  let T : ℝ := 251/250
  have pos : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos pos)
  refine ⟨B,?_⟩
  intro n hn ha mod4 mass
  by_contra! high
  have ub := cap n hn mass high
  rw [Real.exp_log (by linarith : 0<T)] at ub
  have lower := FableTwoModFour1052.hub_mass_gt_of_two_mod_four hn ha mod4
  have realLower : T<(∏p∈repeats n,(1+1/(p:ℝ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1)) := by
    have z := (Rat.cast_lt (K:=ℝ)).mpr lower
    push_cast at z
    exact z
  exact (not_lt_of_ge ub) realLower

/-- A repeated odd prime stays bounded, unless the simple-prime chain through
5 and 3 is present. In the exceptional case 4 divides the binary exponent. -/
theorem smallRepeated_or_chain (H : ℝ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨ (4∣n.factorization 2 ∧ 3∈simples n ∧ 5∈simples n ∧
      ∃s∈simples n,5∣s+1) := by
  let T : ℝ := 1001/1000
  have pos : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos pos)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases ex : 3∈simples n ∧ 5∈simples n ∧ ∃s∈simples n,5∣s+1
  · obtain ⟨s,hs,dv⟩ := ex.2.2
    exact Or.inr ⟨FableTwoModFour1052.four_dvd_of_chain hn ex.1 ex.2.1 hs dv,ex⟩
  left
  by_contra! high
  have ub := cap n hn mass high
  rw [Real.exp_log (by linarith : 0<T)] at ub
  have rational : (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1001/1000 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact ub
  have gap := FableTwoModFour1052.prefix_gap_explicit_of_no_chain hn ha ex (repeats n) (Subset.refl _) rational
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at gap
  norm_num at gap

#print axioms smallRepeated_or_chain

#print axioms productsNearOne
#print axioms smallRepeated_of_two_mod_four
end Erdos1052.RepeatedMassSieve
