import FixedWindowHubSieve1052

/-! At a sufficiently high binary exponent, a repeated odd prime is bounded
by one fixed power of the logarithm of that exponent. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052 Erdos1052.PrimeSieve

theorem contribution_le_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    contribution n≤Real.exp ((∑p∈repeats n,1/(p:ℝ)^2)+4*mass (hubEnds n)) := by
  unfold contribution mass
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

theorem two_power_ge (d : ℕ) : d≤2^d := (Nat.lt_two_pow_self (n:=d)).le

theorem num_le_power (a d : ℕ) :
    (d:ℝ)*((a:ℝ)+2)≤(2:ℝ)^(d+(a+2).log2+1) := by
  have first := two_power_ge d
  have second := (Nat.lt_log2_self (n:=a+2)).le
  have h := Nat.mul_le_mul first second
  rw [←pow_add] at h
  exact_mod_cast (by simpa [Nat.add_assoc] using h : d*(a+2)≤2^(d+(a+2).log2+1))

private theorem boundCost {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (dp : 0<d) :
    let a := n.factorization 2
    let J := d+(a+2).log2+1
    let y := (J+2)^d
    (∀r∈repeats n,2*y^4<r) →
      contribution n≤Real.exp ((10+12*upperConstant*Real.exp 2)/(d:ℝ)) := by
  intro a J y far
  have yp : 0<y := Nat.pow_pos (by dsimp [J]; omega)
  have jp : 0<J := by dsimp [J]; omega
  have dpos : (0:ℝ)<d := by exact_mod_cast dp
  have apos : (0:ℝ)<(a:ℝ)+2 := by positivity
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have dy : d≤y := (two_power_ge d).trans (Nat.pow_le_pow_left (by omega : 2≤J+2) d)
  have y4 : y≤y^4 := Nat.le_self_pow (by decide) _
  have squares := SquareDivisorTail.reciprocalSquares dp (repeats n) (fun r hr=>by have := far r hr; omega)
  have mid := mul_le_mul_of_nonneg_left (densityLog jp dp) cp
  change upperConstant*(densityTo y*(1+Real.log J))≤upperConstant*(3*Real.exp 2/d) at mid
  have pay := hubWindow (J:=J) hn yp far
  have ys : (y:ℝ)⁻¹≤(d:ℝ)⁻¹ := inv_anti₀ dpos (by exact_mod_cast dy)
  have huge : (d:ℝ)*((a:ℝ)+2)≤(2:ℝ)^J := num_le_power a d
  have endCost : ((a:ℝ)+2)*((2:ℝ)^J)⁻¹≤(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) dpos]
    linarith only [huge]
  have total := contribution_le_exp hn
  apply total.trans (Real.exp_le_exp.mpr ?_)
  change mass (hubEnds n)≤(y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log J)+((a:ℝ)+2)*((2:ℝ)^J)⁻¹ at pay
  rw [div_eq_mul_inv] at mid squares ⊢
  linarith only [squares,mid,pay,ys,endCost]

theorem scaleUpper (a d : ℕ) :
    let X := (a+2).log2+2
    let J := d+(a+2).log2+1
    2*((J+2)^d)^4≤X^((d+2)*d*4+1) := by
  intro X J
  have x2 : 2≤X := by dsimp [X]; omega
  have t := Nat.lt_two_pow_self (n:=d+1)
  have ge : d+2≤X^(d+1) := (show d+2≤2^(d+1) by omega).trans (Nat.pow_le_pow_left x2 _)
  have base : J+2≤X^(d+2) := by
    rw [show d+2=d+1+1 by omega,pow_succ]
    have h1 := Nat.mul_le_mul_right X ge
    have h2 := Nat.mul_le_mul_left (d+1) x2
    dsimp only [X,J] at *
    nlinarith only [h1,h2]
  have power := Nat.pow_le_pow_left (Nat.pow_le_pow_left base d) 4
  calc
    2*((J+2)^d)^4 ≤ X*((X^(d+2))^d)^4 := Nat.mul_le_mul x2 power
    _ = X*X^((d+2)*d*4) := by rw [pow_mul X ((d+2)*d) 4,pow_mul X (d+2) d]
    _ = X^((d+2)*d*4+1) := by rw [pow_succ,Nat.mul_comm]

theorem leastRepeatedPolylog :
    ∃K : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
      ∃r∈repeats n,r≤((n.factorization 2+2).log2+2)^K := by
  obtain ⟨B,certificate⟩ := gap_leastRepeatedBound
  let t : ℝ := 1+1/10^25
  have tp : 1<t := by norm_num [t]
  have lp := Real.log_pos tp
  obtain ⟨d,large⟩ := exists_nat_gt ((10+12*upperConstant*Real.exp 2)/Real.log t+1)
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have nn : 0≤(10+12*upperConstant*Real.exp 2)/Real.log t := by positivity
  have dr : (0:ℝ)<d := by linarith only [large,nn]
  have dp : 0<d := by exact_mod_cast dr
  have budget : (10+12*upperConstant*Real.exp 2)/(d:ℝ)≤Real.log t := by
    have grab := (div_lt_iff₀ lp).mp (by linarith only [large] : (10+12*upperConstant*Real.exp 2)/Real.log t<d)
    apply (div_le_iff₀ dr).mpr
    linarith only [grab]
  let K := max B ((d+2)*d*4+1)
  refine ⟨K,?_⟩
  intro n hn ten
  let a := n.factorization 2
  let X := (a+2).log2+2
  let J := d+(a+2).log2+1
  let y := (J+2)^d
  have x2 : 2≤X := by dsimp [X]; omega
  have xpos : 0<X := by omega
  have scale : 2*y^4≤X^K := (scaleUpper a d).trans (Nat.pow_le_pow_right xpos (le_max_right ..))
  by_contra! far
  have hi (r : ℕ) (hr : r∈repeats n) : 2*y^4<r := scale.trans_lt (far r hr)
  have c := (boundCost hn dp hi).trans (Real.exp_le_exp.mpr budget)
  rw [Real.exp_log (lt_trans zero_lt_one tp)] at c
  obtain ⟨r,hr,small⟩ := certificate n hn ten c
  have sb : B≤X^K := ((two_power_ge B).trans (Nat.pow_le_pow_left x2 B)).trans
    (Nat.pow_le_pow_right xpos (le_max_left ..))
  exact (not_lt_of_ge (small.trans sb)) (far r hr)

#print axioms contribution_le_exp
#print axioms leastRepeatedPolylog
end Erdos1052.RepeatedMassSieve.HubGap

