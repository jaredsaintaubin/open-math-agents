import SimpleWindowProduct1052

/-! A finite-window product inequality for one fixed repeated odd prime power. -/
namespace Erdos1052.SinglePowerWindow
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052 RepeatedMassSieve

def OnlyPower (n r e : ℕ) := repeats n={r} ∧ n.factorization r=e

theorem primeData {n r e : ℕ} (core : OnlyPower n r e) : r.Prime ∧ r≠2 ∧ r∈n.primeFactors := by
  have hr : r∈repeats n := core.1 ▸ mem_singleton_self _
  have h := mem_repeats.mp hr
  exact ⟨Nat.prime_of_mem_primeFactors h.1,h.2.1,h.1⟩

theorem subsetSupply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (ss : S⊆simples n) : (∏p∈S,(p+1))∣2*n := by
  have sub : S⊆n.primeFactors := fun q hq=>(mem_simples.mp (ss hq)).1
  have allow := prod_dvd_prod_of_subset _ _ (fun q=>1+q^n.factorization q) sub
  have eq : (∏q∈S,(1+q^n.factorization q))=∏q∈S,(q+1) :=
    prod_congr rfl (fun q hq=>by rw [(mem_simples.mp (ss hq)).2.2,pow_one,add_comm])
  rwa [eq,prod_succ hn] at allow

theorem hubCard {n r e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : OnlyPower n r e) :
    (hubEnds n).card≤e := by
  have data := primeData core
  have sub : hubEnds n⊆simples n := filter_subset ..
  have each (p : ℕ) (hp : p∈hubEnds n) : r∣p+1 := by
    have h := (mem_filter.mp hp).2
    rw [core.1,mem_singleton] at h
    exact h ▸ (lop_spec p).1
  have d := (prod_dvd_prod_of_dvd (fun _ : ℕ=>r) (fun p : ℕ=>p+1) each).trans (subsetSupply hn sub)
  rw [prod_const] at d
  have cop := ((Nat.coprime_primes data.1 Nat.prime_two).mpr data.2.1).pow_left (hubEnds n).card
  have h := (data.1.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left d)
  rwa [core.2] at h

theorem upper {n r e X a₀ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : OnlyPower n r e)
    (xp : 4≤X) (ha : a₀≤n.factorization 2) :
    let S := windowHead n X
    2 ≤ (1+1/(2:ℚ)^a₀)*(1+1/(r:ℚ)^e)*(∏p∈S,(1+1/(p:ℚ)))*
      pathWeight X^(S.card+e)*(((X:ℚ)+1)/((X:ℚ)-3)) := by
  let S := windowHead n X
  have h := simpleWindowProductHighHubs hn xp xp (fun p hp gt _=>gt.le)
  have sub : highHubEnds n X⊆hubEnds n := filter_subset ..
  have hc : (highHubEnds n X).card≤e := (card_le_card sub).trans (hubCard hn core)
  have dx : (0:ℚ)<(X:ℚ)-1 := by exact_mod_cast (by omega : 0<(X:ℤ)-1)
  have path : 1≤pathWeight X := (le_div_iff₀ dx).mpr (by linarith)
  have bound : (∏q∈highHubEnds n X,pathWeight q)≤pathWeight X^e := by
    calc
      _ ≤ ∏_∈highHubEnds n X,pathWeight X := prod_le_prod
        (fun q hq=>by
          have le := (simple_prime (mem_filter.mp (sub hq)).1).1.two_le
          exact div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(q:ℤ)-1)))
        (fun q hq=>B_anti (by omega) (mem_filter.mp hq).2.le)
      _ = _ := prod_const ..
      _ ≤ _ := pow_le_pow_right₀ path hc
  have sf : (freeHead S).card≤S.card := card_le_card (filter_subset ..)
  have pp := pow_le_pow_right₀ path sf
  have sp : (0:ℚ)≤∏p∈S,(1+1/(p:ℚ)) := prod_nonneg (fun _ _=>by positivity)
  have mer : (0:ℚ)≤((X:ℚ)+1)/((X:ℚ)-3) := div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(X:ℤ)-3))
  let w := (∏p∈S,(1+1/(p:ℚ)))*pathWeight X^(S.card+e)*(((X:ℚ)+1)/((X:ℚ)-3))
  have cap : (∏q∈simples n,(1+1/(q:ℚ)))≤w := by
    have pcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pp sp) mer
    have hpos : (0:ℚ)≤∏q∈highHubEnds n X,pathWeight q := by
      apply prod_nonneg
      intro q hq
      have lt := (mem_filter.mp hq).2
      exact div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(q:ℤ)-1))
    have ppos := zero_le_one.trans path
    have cc := mul_le_mul pcap bound hpos (mul_nonneg (mul_nonneg sp (pow_nonneg ppos _)) mer)
    apply h.trans (cc.trans_eq ?_)
    dsimp only [w]
    rw [pow_add]
    ring
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn,
    core.1,Finset.prod_singleton,core.2] at full
  have bcap := mul_le_mul_of_nonneg_right (binary_le ha) (show (0:ℚ)≤1+1/(r:ℚ)^e by positivity)
  have total := mul_le_mul bcap cap (prod_nonneg (fun _ _=>by positivity)) (by positivity)
  apply full.trans (total.trans_eq ?_)
  dsimp only [w]
  ring

#print axioms upper
end Erdos1052.SinglePowerWindow

