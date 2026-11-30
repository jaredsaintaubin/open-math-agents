import LeastRepeatedMass1052

/-! The known dyadic certificate only requires a fixed bound on the product
over repeated primes and simple primes feeding them. The intermediate proofs
below specialize the verified finite exclusions to that numerical bound. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052

noncomputable def contribution (n : ℕ) : ℝ :=
  (∏p∈repeats n,(1+1/(p:ℝ)^n.factorization p))*
  (∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1))

def Close (n : ℕ) : Prop := contribution n≤1+1/10^25

private theorem closeCap (T : ℝ) (slack : 1+1/10^25≤T) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → Close n → (∀r∈repeats n,B<r) →
    (∏p∈repeats n,(1+1/(p:ℝ)^n.factorization p))*
    (∏q∈hubEnds n,((q:ℝ)+1)/((q:ℝ)-1))≤T :=
  ⟨0,fun _ _ h _=>le_trans h slack⟩
section
open Finset FablePrefixGap1052
theorem gap_smallRepeated_or_chain : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n →
    (∃r∈repeats n,r≤B) ∨ (4∣n.factorization 2 ∧ 3∈simples n ∧ 5∈simples n ∧
      ∃s∈simples n,5∣s+1) := by
  let T : ℝ := 1001/1000
  have pos : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := closeCap T (by norm_num [T])
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases ex : 3∈simples n ∧ 5∈simples n ∧ ∃s∈simples n,5∣s+1
  · obtain ⟨s,hs,dv⟩ := ex.2.2
    exact Or.inr ⟨FableTwoModFour1052.four_dvd_of_chain hn ex.1 ex.2.1 hs dv,ex⟩
  left
  by_contra! high
  have ub := cap n hn mass high
  have rational : (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p)) *
      (∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1001/1000 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact ub
  have gap := FableTwoModFour1052.prefix_gap_explicit_of_no_chain hn ha ex (repeats n) (Subset.refl _) rational
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at gap
  norm_num at gap
end

section
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham
theorem gap_smallRepeated_of_binary_order (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n → (¬2^D∣n.factorization 2) → ∃r∈repeats n,r≤B := by
  obtain ⟨B,guar⟩ := gap_smallRepeated_or_chain
  refine ⟨max B (Nat.fermatNumber D),?_⟩
  intro n hn ha harm notdvd
  rcases guar n hn ha harm with ⟨r,hr,rb⟩|⟨four,three,five,_⟩
  · exact ⟨r,hr,rb.trans (le_max_left ..)⟩
  obtain ⟨k,t,r,_,_,eq,rep,_,_,_,rb⟩ := repeatedFermatOfChain hn (by omega) four three five
  have less : k<D := by
    by_contra! ge
    exact notdvd (eq ▸ (pow_dvd_pow 2 ge).trans (dvd_mul_right _ _))
  have mono : Nat.fermatNumber k≤Nat.fermatNumber D := by
    unfold Nat.fermatNumber
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) less.le)) _
  exact ⟨r,rep,(rb.trans mono).trans (le_max_right ..)⟩
end

section
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052
theorem gap_smallRepeated_or_smallSupplier :
    ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n →
    (∃r∈repeats n,r≤B) ∨
    (4∣n.factorization 2 ∧ 3∈simples n ∧ 5∈simples n ∧ ∃s∈simples n,s<600 ∧ 5∣s+1) := by
  classical
  obtain ⟨B₁,chain⟩ := gap_smallRepeated_or_chain
  let T : ℝ := 10001/10000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B₂,mass⟩ := closeCap T (by norm_num [T])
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
  let loss : ℚ := 601/599
  change _ ≤ (4097/4096:ℚ)*(loss*kTwo*(∏q∈hubEnds n,((q:ℚ)+1)/((q:ℚ)-1))) at base
  have val : (4097/4096:ℚ)*(loss*kTwo)*(10001/10000)<2 := by norm_num [loss,kTwo,W7]
  have cp : (0:ℚ)≤4097/4096*(loss*kTwo) := by norm_num [loss,kTwo,W7]
  linarith only [full,mul_le_mul_of_nonneg_left base non,mul_le_mul_of_nonneg_left rational cp,val]
end

section
open Finset FablePrefixGap1052 FableTwoModFour1052
theorem gap_smallRepeated_or_threeSuppliers (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ (19∈simples n ∨ 79∈simples n ∨ 139∈simples n)) := by
  obtain ⟨B₁,chain⟩ := gap_smallRepeated_or_smallSupplier
  obtain ⟨B₂,ord⟩ := gap_smallRepeated_of_binary_order D
  let B := max 600 (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases small : ∃r∈repeats n,r≤B
  · exact Or.inl small
  right
  have hi (r : ℕ) (hr : r∈repeats n) : B<r := lt_of_not_ge (fun le=>small ⟨r,hr,le⟩)
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  have b6 : 600≤B := le_max_left .. 
  have dv : 2^D∣n.factorization 2 := by
    by_contra no
    obtain ⟨r,hr,h⟩ := ord n hn ha mass no
    exact small ⟨r,hr,h.trans b2⟩
  obtain ⟨four,h3,h5,s,hs,lt,sd⟩ := (chain n hn ha mass).resolve_left (by
    rintro ⟨r,hr,h⟩
    exact small ⟨r,hr,h.trans b1⟩)
  refine ⟨dv,four,h3,h5,?_⟩
  rcases supplierList hn h3 h5 hs lt sd (fun r hr=>b6.trans_lt (hi r hr)) with eq|eq|eq
  · exact Or.inl (eq ▸ hs)
  · exact Or.inr (Or.inl (eq ▸ hs))
  · exact Or.inr (Or.inr (eq ▸ hs))
end

section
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

theorem gap_smallRepeated_or_twoSuppliers (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ (19∈simples n ∨ 79∈simples n)) := by
  obtain ⟨B₁,alts⟩ := gap_smallRepeated_or_threeSuppliers D
  let T : ℝ := 1001/1000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B₂,cap⟩ := closeCap T (by norm_num [T])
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
  apply (exclude139 hn ha h3 h5 h7 h _).elim
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ub
end

section
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine
theorem gap_smallRepeated_of_seventyNine : ∃ B : ℕ,∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 16≤n.factorization 2 →
    Close n →
    3∈simples n → 5∈simples n → 79∈simples n → ∃r∈repeats n,r≤B := by
  classical
  let T : ℝ := 100001/100000
  have tp : 1<T := by norm_num [T]
  obtain ⟨B,cap⟩ := closeCap T (by norm_num [T])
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
end

section
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine
theorem gap_smallRepeated_or_nineteen (D : ℕ) : ∃ B : ℕ,∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    Close n →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ 19∈simples n) := by
  obtain ⟨B₁,alts⟩ := gap_smallRepeated_or_twoSuppliers (max D 4)
  obtain ⟨B₂,cap⟩ := gap_smallRepeated_of_seventyNine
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
end

section
open Finset FablePrefixGap1052 FableTwoModFour1052 SeventyNine
theorem gap_nearFreeUpper {c : ℚ} (cp : 0<c) (ct : c<2) (slack : (1+1/10^25:ℚ)≤(1+2/c)/2) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 16≤n.factorization 2 → Close n →
    (∀r∈repeats n,B<r) → ∀X : ℕ,4≤X →
    c < freeUpper X (windowHead n X) (freeHead (windowHead n X)) := by
  classical
  let t : ℚ := (1+2/c)/2
  have top : 1<t := by dsimp [t]; have : (1:ℚ)<2/c := (lt_div_iff₀ cp).mpr (by simpa using ct); linarith
  have lt : c*t<2 := by dsimp [t]; field_simp; linarith
  have tp : (1:ℝ)<(t:ℝ) := by exact_mod_cast top
  obtain ⟨B,cap⟩ := closeCap (t:ℝ) (le_trans (by norm_num : (1+1/10^25:ℝ)≤((1+1/10^25:ℚ):ℝ)) ((Rat.cast_le (K:=ℝ)).mpr (show (1+1/10^25:ℚ)≤t from slack)))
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
end

section
open Finset FablePrefixGap1052
theorem gap_smallRepeated_or_matchedCore (D : ℕ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → Close n →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ matchedCore⊆simples n) := by
  obtain ⟨B₁,first⟩ := gap_smallRepeated_or_nineteen (max D 4)
  let c : ℚ := 199999999/100000000
  obtain ⟨B₂,weight⟩ := gap_nearFreeUpper (by norm_num [c] : 0<c) (by norm_num [c] : c<2) (by norm_num [c])
  let B := max 65536 (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases small : ∃r∈repeats n,r≤B
  · exact Or.inl small
  right
  have hi (r : ℕ) (hr : r∈repeats n) : B<r := lt_of_not_ge (fun le=>small ⟨r,hr,le⟩)
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  have num : 65536≤B := le_max_left ..
  obtain ⟨dv,_,h3,h5,h19⟩ := (first n hn ha mass).resolve_left (by
    rintro ⟨r,hr,le⟩
    exact small ⟨r,hr,le.trans b1⟩)
  have dv16 : 16∣n.factorization 2 := (pow_dvd_pow 2 (le_max_right D 4)).trans dv
  have near := weight n hn (Nat.le_of_dvd (by omega) dv16) mass
    (fun r hr=>b2.trans_lt (hi r hr)) 65536 (by decide)
  obtain ⟨h7,h31,h223,h607,h3967⟩ := Nineteen.forcedPairs hn h3 h5 h19 (fun r hr=>num.trans_lt (hi r hr)) near
  refine ⟨(pow_dvd_pow 2 (le_max_left ..)).trans dv,?_⟩
  simpa only [matchedCore,insert_subset_iff,singleton_subset_iff] using
    And.intro h3 ⟨h5,h7,h19,h31,h223,h607,h3967⟩
end

section
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052
theorem gap_dyadicNecessary : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    128≤n.factorization 2 → Close n → (∀r∈repeats n,B<r) →
    ∀i : ℕ, 2 ≤ i →
    let X := 2^i
    let S := windowHead n X
    (2*(marginScale:ℚ)-1)/marginScale < bareUpper X S (freeHead S) := by
  classical
  let t : ℚ := 1+1/10^24
  have tp : (1:ℝ)<(t:ℝ) := by norm_num [t]
  obtain ⟨B,cap⟩ := closeCap (t:ℝ) (by norm_num [t])
  refine ⟨B,?_⟩
  intro n hn ha mass high i ip
  let X := 2^i
  let S := windowHead n X
  let Y := 2*X-1
  have xp : 4≤X := (Nat.pow_le_pow_right (by decide : 0<2) ip)
  have yp : 4≤Y := by dsimp only [Y]; omega
  have ye : (Y:ℚ)=2*X-1 := by dsimp [Y]; rw [Nat.cast_sub (by omega : 1≤2*X)]; push_cast; ring
  have mers (p : ℕ) (_ : p∈simples n) (gt : X<p) (one : lop p=1) : Y≤p := by
    obtain ⟨k,eq⟩ := (lop_spec p).2.1 one
    have lt : i<k := by
      by_contra! ge
      have pw := Nat.pow_le_pow_right (by decide : 0<2) ge
      dsimp only [X] at gt
      omega
    have ge := Nat.pow_le_pow_right (by decide : 0<2) lt
    rw [pow_succ] at ge
    dsimp only [Y,X]
    omega
  let U := bareUpper X S (freeHead S)
  let c : ℚ := (2*(marginScale:ℚ)-1)/marginScale
  change c<U
  by_contra! hU
  have win : (∏p∈simples n,(1+1/(p:ℚ)))≤U*(∏q∈hubEnds n,pathWeight q) := by
    apply (simpleWindowProductFree hn xp yp mers).trans_eq
    dsimp only [U,bareUpper,S]
    rw [ye]
    ring_nf
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/2^128 :=
    (binary_le (m:=128) ha)
  have hubpos : (0:ℚ)≤∏q∈hubEnds n,pathWeight q := hub_nonneg n
  have sb := mul_le_mul bin win (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  let R := (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p))
  have non : 0≤R := prod_nonneg (fun _ _=>by positivity)
  have ub := cap n hn mass high
  have rat : R*(∏q∈hubEnds n,pathWeight q) ≤ t := by
    apply (Rat.cast_le (K:=ℝ)).mp
    dsimp only [R,pathWeight]
    push_cast
    exact ub
  let b : ℚ := 1+1/2^128
  have bp : 0≤b := by norm_num [b]
  have cp : 0≤b*c := by norm_num [b,c,marginScale]
  have lc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hubpos) (mul_nonneg non bp)
  have uc := mul_le_mul_of_nonneg_left rat cp
  have exactGap : b*c*t<2 := by norm_num [b,c,t,marginScale]
  change (1+1/(2:ℚ)^n.factorization 2)*(∏p∈simples n,(1+1/(p:ℚ)))≤b*(U*(∏q∈hubEnds n,pathWeight q)) at sb
  have cur := mul_le_mul_of_nonneg_left sb non
  change 2 ≤ ((1+1/(2:ℚ)^n.factorization 2)*R)*(∏q∈simples n,(1+1/(q:ℚ))) at full
  apply (not_lt_of_ge _ exactGap)
  calc
    2 ≤ _ := full
    _ = R*((1+1/(2:ℚ)^n.factorization 2)*(∏q∈simples n,(1+1/(q:ℚ)))) := by ac_rfl
    _ ≤ _ := cur
    _ = (R*b)*(U*(∏q∈hubEnds n,pathWeight q)) := by ac_rfl
    _ ≤ _ := lc
    _ = (b*c)*(R*(∏q∈hubEnds n,pathWeight q)) := by ac_rfl
    _ ≤ _ := uc
end

section
open Finset FablePrefixGap1052 _root_.Erdos1052.RepeatedMassSieve.Dyadic
theorem gap_leastRepeatedBound : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → Close n → ∃r∈repeats n,r≤B := by
  obtain ⟨B₁,forced⟩ := gap_smallRepeated_or_matchedCore 7
  obtain ⟨B₂,window⟩ := gap_dyadicNecessary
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
end

#print axioms gap_leastRepeatedBound
end Erdos1052.RepeatedMassSieve.HubGap
