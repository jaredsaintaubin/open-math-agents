import FableSaturatedSupply1052Count

/-! The reduction of H2 of R2.H1.R3.H2.R1.H1.R3 (Erdős problem 1052) to the
giant tall primes.

`H2_of_sieve_matching_giantFree`: assume the upper-bound sieve `SieveUpper C`
and a bound `K` on the full-order matchings (`MatchingBound K`, the statement
of R2.H1.R3.H1.R5.H2 with an explicit bound). Assume that at each large scale
`j` each tall prime `q` has a full-order recipient `r` with `r ≤ v_q(n)^a` or
`r ≤ (2^(j/4))^(giantHeight K a j + 1)`. Then H2 holds.

The height `giantHeight K a j` is not bounded (`giantHeight_large`).

`SieveUpper`, `MatchingBound` and `GiantFreeH2` are hypotheses. This file
proves none of them. It does not prove H2. -/

namespace FableSaturatedSupply1052
open PrimitiveSmooth1052 FableSieveTail1052

private theorem pow7step (t : ℕ) (lt : 10≤t) : (t+1)^7 ≤ 2*t^7 := by
  have h : 10*(t+1) ≤ 11*t := by omega
  have h7 := Nat.pow_le_pow_left h 7
  rw [mul_pow,mul_pow] at h7
  generalize (t+1)^7 = X at h7 ⊢
  generalize t^7 = Y at h7 ⊢
  norm_num at h7
  omega

private theorem pow7 (t : ℕ) (lt : 64≤t) : t^7 ≤ 2^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => norm_num
  | succ z ih =>
    rw [show 64+(z+1)=(64+z)+1 by omega,pow_succ (2:ℕ)]
    have step := pow7step (64+z) (by omega)
    generalize (64+z+1)^7 = X at step ⊢
    generalize (64+z)^7 = Y at step ih ⊢
    generalize 2^(64+z) = Z at ih ⊢
    omega

/-- Each scale from `4 * max K 73728` on is large for `K`. -/
theorem large_eventually (K : ℕ) : ∃J₁ : ℕ,∀j : ℕ,J₁≤j → Large K j := by
  refine ⟨4*max K 73728,?_⟩
  intro j hj
  unfold Large
  have wK : K≤j/4 := by have := le_max_left K 73728; omega
  have wB : 73728≤j/4 := by have := le_max_right K 73728; omega
  have j2 : j+2≤9*(j/4) := by omega
  have j1 : j+1≤8*(j/4) := by omega
  calc
    16*K*(j/4)*(j+2)*(j+1)^3 ≤ 16*(j/4)*(j/4)*(9*(j/4))*(8*(j/4))^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 wK)) j2)
        (Nat.pow_le_pow_left j1 3)
    _ = 73728*(j/4)^6 := by ring
    _ ≤ (j/4)*(j/4)^6 := Nat.mul_le_mul_right _ wB
    _ = (j/4)^7 := by ring
    _ ≤ 2^(j/4) := pow7 _ (by omega)

/-- The window inequality of `unsaturated_of_fewTall` holds for each fixed count `T` at each
large scale. -/
theorem window_eventually (T : ℕ) : ∃J₀ : ℕ,∀j : ℕ,J₀≤j →
    Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1) := by
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have tn : (0:ℝ)≤T := Nat.cast_nonneg T
  have ep : 0<Real.exp 4 := Real.exp_pos 4
  have hc : (0:ℝ)<Real.log 2/(8*(Real.exp 4*T+1)) := by positivity
  have ev := (Real.isLittleO_pow_log_id_atTop (n:=2)).bound hc
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max 8 (Nat.ceil X),?_⟩
  intro j hj
  have j8 : 8≤j := (le_max_left _ _).trans hj
  have j8r : (8:ℝ)≤j := by exact_mod_cast j8
  have jX : X≤(j:ℝ)+2 := by
    have c₁ := Nat.le_ceil X
    have c₂ : ((Nat.ceil X : ℕ):ℝ)≤j := by exact_mod_cast (le_max_right _ _).trans hj
    linarith
  have b := hX _ jX
  have lpos : 0≤Real.log ((j:ℝ)+2) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id,abs_of_nonneg (by positivity),
    abs_of_nonneg (by linarith)] at b
  have lower : ((j:ℝ)-3)/4*Real.log 2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1) := by
    have h1 : Real.log ((2:ℝ)^(j/4)) ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    rw [Real.log_pow] at h1
    have h2 : ((j:ℝ)-3)/4≤((j/4 : ℕ):ℝ) := by
      have nat : j≤4*(j/4)+3 := by omega
      have real : (j:ℝ)≤4*((j/4 : ℕ):ℝ)+3 := by exact_mod_cast nat
      linarith
    exact (mul_le_mul_of_nonneg_right h2 l2.le).trans h1
  have key : Real.exp 4*(T:ℝ)*(Real.log 2/(8*(Real.exp 4*T+1))) ≤ Real.log 2/8 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg ep.le tn]
  calc
    Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2
        ≤ Real.exp 4*(T:ℝ)*(Real.log 2/(8*(Real.exp 4*T+1))*((j:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = Real.exp 4*(T:ℝ)*(Real.log 2/(8*(Real.exp 4*T+1)))*((j:ℝ)+2) := by ring
    _ ≤ Real.log 2/8*((j:ℝ)+2) := mul_le_mul_of_nonneg_right key (by linarith)
    _ ≤ ((j:ℝ)-3)/4*Real.log 2 := by nlinarith
    _ ≤ _ := lower

/-- The largest count that the window inequality permits at the scale `j`. -/
noncomputable def hubCount (j : ℕ) : ℕ :=
  Nat.floor (Real.log (((2^(j/4) : ℕ):ℝ)+1)/(Real.exp 4*(Real.log ((j:ℝ)+2))^2))

theorem hubCount_window (j : ℕ) :
    Real.exp 4*(hubCount j:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1) := by
  have jn : (0:ℝ)≤j := Nat.cast_nonneg j
  have lpos : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith)
  have dpos : 0<Real.exp 4*(Real.log ((j:ℝ)+2))^2 := by positivity
  have yn : (0:ℝ)≤((2^(j/4) : ℕ):ℝ) := Nat.cast_nonneg _
  have num : 0≤Real.log (((2^(j/4) : ℕ):ℝ)+1) := Real.log_nonneg (by linarith)
  have fl : (hubCount j:ℝ) ≤
      Real.log (((2^(j/4) : ℕ):ℝ)+1)/(Real.exp 4*(Real.log ((j:ℝ)+2))^2) :=
    Nat.floor_le (div_nonneg num dpos.le)
  have m := (le_div_iff₀ dpos).mp fl
  calc
    Real.exp 4*(hubCount j:ℝ)*(Real.log ((j:ℝ)+2))^2
        = (hubCount j:ℝ)*(Real.exp 4*(Real.log ((j:ℝ)+2))^2) := by ring
    _ ≤ _ := m

/-- The count `hubCount j` is not bounded. -/
theorem hubCount_large (T : ℕ) : ∃J₀ : ℕ,∀j : ℕ,J₀≤j → T≤hubCount j := by
  obtain ⟨J₀,h⟩ := window_eventually T
  refine ⟨J₀,fun j hj=>?_⟩
  have jn : (0:ℝ)≤j := Nat.cast_nonneg j
  have lpos : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith)
  have dpos : 0<Real.exp 4*(Real.log ((j:ℝ)+2))^2 := by positivity
  apply Nat.le_floor
  rw [le_div_iff₀ dpos]
  calc
    (T:ℝ)*(Real.exp 4*(Real.log ((j:ℝ)+2))^2)
        = Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 := by ring
    _ ≤ _ := h j hj

/-- A bound `K` on the full-order matchings. Hypothesis H2 of reduction R2.H1.R3.H1.R5 says
that some `K` has this property. -/
def MatchingBound (K : ℕ) : Prop :=
  ∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    4≤(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)).card →
    ∀A : Finset ℕ,(∀p∈A,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p≠1) →
    ∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
    (∀p∈A,f p∈n.primeFactors ∧ f p≠2 ∧ f p∣p^n.factorization p+1 ∧
      orderOf (p:ZMod (f p))=2*n.factorization p) → A.card≤K

theorem matching_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H2 ↔ ∃K : ℕ,MatchingBound K := Iff.rfl

theorem MatchingBound.mono {K L : ℕ} (h : MatchingBound K) (le : K≤L) : MatchingBound L :=
  fun n hn four A rep f inj edges=>(h n hn four A rep f inj edges).trans le

/-- In the frame of H2 of #52661: at each scale `j ≥ J` with `2^j ≤ m`, each tall prime `q`
has a full-order recipient `r` with `r ≤ v_q(n)^a` or `r ≤ (2^(j/4))^(h j + 1)`. -/
def GiantFreeH2 (a : ℕ) (h : ℕ→ℕ) : Prop :=
  ∀ c : ℕ, ∃ J B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∀ j : ℕ, J ≤ j → 2^j ≤ m → ∀ q ∈ tallSet n j, ∃ r : ℕ, fullEdge n q r ∧
        (r ≤ (n.factorization q)^a ∨ r ≤ (2^(j/4))^(h j+1))

/-- The threshold of `FablePolynomialBox1052.polynomialBoxCount` holds at each large scale. -/
theorem thr_of_le {K a j : ℕ} (kp : 1≤K) (large : Large K j)
    (jT : 4*(16^(max 16 (a*K)))^a≤j) : (16^(max 16 (a*K)))^a≤floorExp j := by
  have one : 1≤(16^(max 16 (a*K)))^a := Nat.one_le_pow _ _ (pow_pos (by decide) _)
  have fw := floor_window kp large (by omega)
  have lt : j/4<2^(j/4) := Nat.lt_two_pow_self
  omega

/-- A matching bound and the absence of giant tall primes give the count of
`FableSieveTail1052.FewTallH2`. -/
theorem fewTall_of_giantFree {K a : ℕ} (kp : 1≤K) (ap : 0<a) (matching : MatchingBound K)
    (h : ℕ→ℕ) (free : GiantFreeH2 a h) :
    FewTallH2 (fun j=>(K+4*a*(4*(a*3)+1)*K^2)+(K+h j*K^2)) (fun j=>2^(j/4)) := by
  classical
  obtain ⟨J₁,hJ₁⟩ := large_eventually K
  intro c
  obtain ⟨J,B,hf⟩ := free c
  refine ⟨max J (max J₁ (4*(16^(max 16 (a*K)))^a)),B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far j jl jm
  have jJ : J≤j := (le_max_left _ _).trans jl
  have jL : J₁≤j := ((le_max_left _ _).trans (le_max_right _ _)).trans jl
  have jT : 4*(16^(max 16 (a*K)))^a≤j := ((le_max_right _ _).trans (le_max_right _ _)).trans jl
  have large := hJ₁ j jL
  have free' := hf n hn four U sub prod sorted nonempty mb far j jJ jm
  have matching' : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K :=
    fun A subA f inj edges=>matching n hn four A
      (fun p hp=>Finset.mem_filter.mp (tall_source hn kp large (subA hp)).1) f inj edges
  have thr := thr_of_le kp large jT
  have split := tallSplit (h:=h j) hn kp ap large thr matching'
  have empty : giantSet n j a (h j)=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨qt,giant⟩ := Finset.mem_filter.mp hq
    obtain ⟨r,edge,bound⟩ := free' q qt
    have g := giant r edge
    rcases bound with b | b
    · exact absurd g.1 (not_lt.mpr b)
    · exact absurd g.2 (not_lt.mpr b)
  rw [empty,Finset.card_empty,Nat.zero_add] at split
  exact split

/-- The height of the uniform bound in `H2_of_sieve_matching_giantFree`. -/
noncomputable def giantHeight (K a j : ℕ) : ℕ :=
  (hubCount j-(2*K+4*a*(4*(a*3)+1)*K^2))/K^2

/-- The height `giantHeight K a j` is not bounded. -/
theorem giantHeight_large {K : ℕ} (kp : 1≤K) (a H : ℕ) :
    ∃J₀ : ℕ,∀j : ℕ,J₀≤j → H≤giantHeight K a j := by
  obtain ⟨J₀,h⟩ := hubCount_large (2*K+4*a*(4*(a*3)+1)*K^2+H*K^2)
  refine ⟨J₀,fun j hj=>?_⟩
  unfold giantHeight
  rw [Nat.le_div_iff_mul_le (pow_pos kp _)]
  have := h j hj
  omega

/-- **The reduction of H2 of #52661.** The upper-bound sieve, a matching bound, and the
absence of giant tall primes at large scales give H2. -/
theorem H2_of_sieve_matching_giantFree {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {K a : ℕ}
    (kp : 1≤K) (ap : 0<a) (matching : MatchingBound K)
    (free : GiantFreeH2 a (giantHeight K a)) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  obtain ⟨J₀,hJ₀⟩ := hubCount_large (2*K+4*a*(4*(a*3)+1)*K^2)
  apply H2_of_fewTall cp sieve _ _ J₀ ?_ (fewTall_of_giantFree kp ap matching _ free)
  intro j hj
  have size : (2^(j/4))^4≤2^j := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le : (K+4*a*(4*(a*3)+1)*K^2)+(K+giantHeight K a j*K^2) ≤ hubCount j := by
    have big := hJ₀ j hj
    have d : giantHeight K a j*K^2 ≤ hubCount j-(2*K+4*a*(4*(a*3)+1)*K^2) :=
      Nat.div_mul_le_self _ _
    generalize giantHeight K a j*K^2 = g at d ⊢
    generalize 4*a*(4*(a*3)+1)*K^2 = c at d big ⊢
    omega
  refine ⟨by omega,size,?_⟩
  have w := hubCount_window j
  have cast : (((K+4*a*(4*(a*3)+1)*K^2)+(K+giantHeight K a j*K^2) : ℕ):ℝ) ≤ hubCount j := by
    exact_mod_cast le
  have ep : 0≤Real.exp 4 := (Real.exp_pos 4).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cast ep) (sq_nonneg _)).trans w

/-- The same reduction from the public matching hypothesis R2.H1.R3.H1.R5.H2. The fixed
exponent `a` and the height are selected after the matching bound. -/
theorem H2_of_sieve_R5H2_giantFree {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C)
    (matching : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H2)
    (free : ∀K : ℕ,1≤K → ∃a : ℕ,0<a ∧ GiantFreeH2 a (giantHeight K a)) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  obtain ⟨K,hK⟩ := matching_iff.mp matching
  obtain ⟨a,ap,fr⟩ := free (K+1) (by omega)
  exact H2_of_sieve_matching_giantFree cp sieve (by omega) ap (hK.mono (by omega)) fr

#print axioms large_eventually
#print axioms window_eventually
#print axioms hubCount_window
#print axioms giantHeight_large
#print axioms fewTall_of_giantFree
#print axioms H2_of_sieve_matching_giantFree
#print axioms H2_of_sieve_R5H2_giantFree
end FableSaturatedSupply1052
