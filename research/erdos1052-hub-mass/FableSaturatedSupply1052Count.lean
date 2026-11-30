import FableSaturatedSupply1052

/-! Counts of the tall primes at a saturated scale (Erdős problem 1052).

* `lcmRoom`, `tallLcm`: the least common multiple of the doubled exponents.
* `indexDivisorCount`, `recipientProduct`: the tall primes whose index divides
  one number, and the product of the permitted recipients.
* `massAtRecipients`: the permitted recipients carry the mass of the top
  cyclotomic values of their sources.
* `smallRecipientCount`: the fixed relative bound `r ≤ v_q(n)^a`. The count
  comes from `FablePolynomialBox1052.polynomialBoxCount`.
* `uniformRecipientCount`: the uniform bound `r ≤ (2^(j/4))^(h+1)`.
* `tallSplit`, `saturatedGiants`: the tall primes outside both counts.

The matching bound is a hypothesis of each count. This file does not prove it.
It does not prove H2. -/

namespace FableSaturatedSupply1052
open PrimitiveSmooth1052 FableSieveTail1052 Polynomial

/-- **The least common multiple of the doubled exponents.** More than `u * J` sources as in
`hubRoom` have doubled exponents with least common multiple at least `(A+1)^(u+1)`. -/
theorem lcmRoom {n J u A w θ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (W E : Finset ℕ) (mem : W⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈W,∀s,fullEdge n p s → s∈E)
    (small : ∀p∈W,p≤2^w) (tall : ∀p∈W,θ≤n.factorization p) (many : u*J<W.card)
    (margin : ∀e : ℕ,θ≤e → 8*(Nat.log 2 (2*e)+1)*J*(w*(A*(u+1))) < e) :
    (A+1)^(u+1) ≤ W.lcm (fun p=>2*n.factorization p) := by
  by_contra! room
  have pos (x : ℕ) (hx : x∈W) : 0<n.factorization x :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
  have lp : 0<W.lcm (fun p=>2*n.factorization p) := by
    apply Nat.pos_of_ne_zero
    intro zero
    obtain ⟨p,hp,hz⟩ := Finset.lcm_eq_zero_iff.mp zero
    have := pos p (Finset.mem_coe.mp hp)
    omega
  have bound := hubRoom hn W E mem cap closed small tall lp
    (fun p hp=>Finset.dvd_lcm hp) room margin
  rw [Nat.add_sub_cancel] at bound
  omega

/-- The least common multiple of the doubled exponents of tall primes at a large scale. -/
theorem tallLcm {n j K u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (S E : Finset ℕ) (sub : S⊆tallSet n j) (cap : E.card≤K)
    (closed : ∀q∈S,∀s,fullEdge n q s → s∈E) (many : u*K<S.card) :
    (2^(j/4))^(u+1) ≤ S.lcm (fun q=>2*n.factorization q) := by
  obtain ⟨q₁,h₁⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have source (q : ℕ) (hq : q∈S) := tall_source hn kp large (sub hq)
  have wp := (source q₁ h₁).2.2.2
  have uw : u+1≤2^(j/4) := by
    have h₁ : u≤u*K := Nat.le_mul_of_pos_right u kp
    have h₂ := (Finset.card_le_card sub).trans (tallSet_card n j)
    omega
  have size := lcmRoom (A:=2^(j/4)-1) (w:=j/4) (θ:=floorExp j) hn S E
    (fun q hq=>(source q hq).1) cap closed (fun q hq=>(tall_prime (sub hq)).2.2)
    (fun q hq=>tall_floor (sub hq)) many (tallMargin kp large wp uw)
  rwa [Nat.sub_add_cancel Nat.one_le_two_pow] at size

/-- **The count of the indices that divide one number.** At a large scale, the tall primes
whose doubled exponent divides `L < (2^(j/4))^(u+1)` number at most `u * K`. -/
theorem indexDivisorCount {n j K u L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (S E : Finset ℕ) (sub : S⊆tallSet n j) (cap : E.card≤K)
    (closed : ∀q∈S,∀s,fullEdge n q s → s∈E) (lp : 0<L)
    (dv : ∀q∈S,2*n.factorization q∣L) (lt : L<(2^(j/4))^(u+1)) : S.card≤u*K := by
  by_contra! many
  have low := tallLcm hn kp large S E sub cap closed many
  have high := Nat.le_of_dvd lp (Finset.lcm_dvd dv)
  omega

/-- **The product of the permitted recipients.** More than `u * K` tall primes at a large
scale, with all full-order recipients in `E`, force
`(2^(j/4))^(u+1) ≤ ∏ (r - 1)` over the members `r ≥ 2` of `E`. -/
theorem recipientProduct {n j K u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (S E : Finset ℕ) (sub : S⊆tallSet n j) (cap : E.card≤K)
    (closed : ∀q∈S,∀s,fullEdge n q s → s∈E) (many : u*K<S.card) :
    (2^(j/4))^(u+1) ≤ ∏r∈E.filter (fun r=>2≤r),(r-1) := by
  by_contra! lt
  have lp : 0<∏r∈E.filter (fun r=>2≤r),(r-1) :=
    Finset.prod_pos (fun r hr=>by have := (Finset.mem_filter.mp hr).2; omega)
  have dv (q : ℕ) (hq : q∈S) : 2*n.factorization q∣∏r∈E.filter (fun r=>2≤r),(r-1) := by
    obtain ⟨src,-,two,-⟩ := tall_source hn kp large (sub hq)
    obtain ⟨r,edge⟩ := exists_edge hn (Finset.mem_filter.mp src).1 (tall_prime (sub hq)).2.1 two
    have inE : r∈E.filter (fun r=>2≤r) := Finset.mem_filter.mpr
      ⟨closed q hq r edge,(Nat.prime_of_mem_primeFactors edge.1).two_le⟩
    exact (edge_dvd_pred edge).trans (Finset.dvd_prod_of_mem (fun r=>r-1) inE)
  have bound := indexDivisorCount hn kp large S E sub cap closed lp dv lt
  omega

/-- **The mass at the permitted recipients.** The product of `(p-1)^φ(2 v_p(n))` over the
sources is at most `4^|W|` times the square of the part of `n` at the permitted recipients. -/
theorem massAtRecipients {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (W E : Finset ℕ)
    (mem : W⊆repeatedSources n) (closed : ∀p∈W,∀r,fullEdge n p r → r∈E) :
    (∏p∈W,(p-1)^(2*n.factorization p).totient) ≤
      4^W.card*(∏r∈E∩(n.primeFactors.erase 2),r^(n.factorization r))^2 := by
  classical
  let B (p : ℕ) := (p-1)^(2*n.factorization p).totient
  let V (p : ℕ) := primitiveValue p (n.factorization p)
  let I (p : ℕ) := indexLargest (2*n.factorization p)
  let Z := ∏r∈E∩(n.primeFactors.erase 2),r^(n.factorization r)
  have data (p : ℕ) (hp : p∈W) : 3≤p ∧ 2≤n.factorization p := by
    obtain ⟨pn,p2,er⟩ := Finset.mem_filter.mp (mem hp)
    have pp := Nat.prime_of_mem_primeFactors pn
    have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    have := pp.two_le
    exact ⟨by omega,by omega⟩
  have zp : 0<Z := Finset.prod_pos fun r hr=>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _
  have bp (p : ℕ) (hp : p∈W) : 0<B p := pow_pos (by have := (data p hp).1; omega) _
  have growth (p : ℕ) (hp : p∈W) : B p≤V p :=
    (sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=p)
      (by have := (data p hp).2; omega : 1<2*n.factorization p)
      (by have := (data p hp).1; omega)).le
  have cost (p : ℕ) (hp : p∈W) : (I p)^2≤4*B p :=
    indexCost (data p hp).1 (by have := (data p hp).2; omega)
  have ip : 0<∏p∈W,I p := by
    apply Finset.prod_pos
    intro p hp
    have two : 2∈(2*n.factorization p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,by have := (data p hp).2; omega⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) two)
  have dvd := primitiveMaxBudget hn W E mem closed
  have le : (∏p∈W,V p)≤(∏p∈W,I p)*Z := Nat.le_of_dvd (Nat.mul_pos ip zp) dvd
  have low : (∏p∈W,B p)≤∏p∈W,V p := Finset.prod_le_prod' growth
  have high : (∏p∈W,I p)^2≤4^W.card*∏p∈W,B p := by
    rw [←Finset.prod_pow,←Finset.prod_const,←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' cost
  have all : (∏p∈W,B p)*(∏p∈W,B p) ≤ (∏p∈W,B p)*(4^W.card*Z^2) := calc
    (∏p∈W,B p)*(∏p∈W,B p) ≤ ((∏p∈W,I p)*Z)*((∏p∈W,I p)*Z) :=
      Nat.mul_le_mul (low.trans le) (low.trans le)
    _ = (∏p∈W,I p)^2*Z^2 := by ring
    _ ≤ (4^W.card*∏p∈W,B p)*Z^2 := Nat.mul_le_mul_right _ high
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left all (Finset.prod_pos bp)

private theorem smallBaseDepth {p e r : ℕ} (ep : 2≤e) (small : p<e^2) (rp : r.Prime) :
    (p^e+1).factorization r ≤ e^3 := by
  have two : 2^((p^e+1).factorization r) ≤ p^e+1 :=
    (Nat.pow_le_pow_left rp.two_le _).trans (Nat.le_of_dvd (Nat.succ_pos _)
      ((rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr le_rfl))
  have base := small.trans_le (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=e)).le 2)
  have upper := Nat.pow_lt_pow_left base (by omega : e≠0)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply two.trans
  apply (show p^e+1 ≤ ((2^e)^2)^e from upper).trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left (e*e) ep])

/-- **The fixed relative count.** At a large scale at most `K + 4a(12a+1)K^2` tall primes `q`
have a full-order recipient `r ≤ v_q(n)^a`. -/
theorem smallRecipientCount {n j K a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (ap : 0<a) (large : Large K j) (thr : (16^(max 16 (a*K)))^a≤floorExp j)
    (S : Finset ℕ) (sub : S⊆tallSet n j)
    (matching : ∀A⊆S,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (small : ∀q∈S,∃r,fullEdge n q r ∧ r≤(n.factorization q)^a) :
    S.card ≤ K+4*a*(4*(a*3)+1)*K^2 := by
  classical
  obtain ⟨A₀,subA,E,aCap,eCap,cover⟩ := matchingCover matching
  have vs : S\A₀⊆S := Finset.sdiff_subset
  have source (q : ℕ) (hq : q∈S) := tall_source hn kp large (sub hq)
  have cardV : (S\A₀).card ≤ 4*a*(4*(a*3)+1)*K^2 := by
    apply Erdos1052.FablePolynomialBox.polynomialBoxCount (b:=3) hn ap (S\A₀) E
      (fun q hq=>(source q (vs hq)).1) eCap cover
      (fun q hq=>thr.trans (tall_floor (sub (vs hq))))
      (fun q hq=>small q (vs hq))
    intro q hq r edge
    obtain ⟨-,le,two,-⟩ := source q (vs hq)
    have less : q<(n.factorization q)^2 := by
      have := Nat.mul_le_mul_left (n.factorization q) two
      rw [sq]
      omega
    exact smallBaseDepth two less (Nat.prime_of_mem_primeFactors edge.1)
  have count := Finset.card_sdiff_add_card_eq_card subA
  omega

/-- **The uniform count.** At a large scale at most `K + h K^2` tall primes have a full-order
recipient `r ≤ (2^(j/4))^(h+1)`. The height `h` is free. -/
theorem uniformRecipientCount {n j K h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (S : Finset ℕ) (sub : S⊆tallSet n j)
    (matching : ∀A⊆S,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (small : ∀q∈S,∃r,fullEdge n q r ∧ r≤(2^(j/4))^(h+1)) :
    S.card ≤ K+h*K^2 := by
  classical
  obtain ⟨A₀,subA,E,aCap,eCap,cover⟩ := matchingCover matching
  have vs : S\A₀⊆S := Finset.sdiff_subset
  have source (q : ℕ) (hq : q∈S) := tall_source hn kp large (sub hq)
  choose! rec hrec using small
  have maps : (S\A₀).image rec⊆E := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    exact cover q hq _ (hrec q (vs hq)).1
  have fiber : ∀c∈(S\A₀).image rec,((S\A₀).filter (fun q=>rec q=c)).card ≤ h*K := by
    intro c _
    by_contra! big
    have uv : (S\A₀).filter (fun q=>rec q=c)⊆S\A₀ := Finset.filter_subset ..
    obtain ⟨q₁,h₁⟩ : ((S\A₀).filter (fun q=>rec q=c)).Nonempty := Finset.card_pos.mp (by omega)
    have same (q : ℕ) (hq : q∈(S\A₀).filter (fun q=>rec q=c)) : rec q=c :=
      (Finset.mem_filter.mp hq).2
    have edges (q : ℕ) (hq : q∈(S\A₀).filter (fun q=>rec q=c)) : fullEdge n q c := by
      have e := (hrec q (vs (uv hq))).1
      rwa [same q hq] at e
    have wp := (source q₁ (vs (uv h₁))).2.2.2
    have uw : h+1≤2^(j/4) := by
      have h₁ : h≤h*K := Nat.le_mul_of_pos_right h kp
      have h₂ := (Finset.card_le_card ((uv.trans vs).trans sub)).trans (tallSet_card n j)
      omega
    have size := hubSize (A:=2^(j/4)-1) (w:=j/4) (θ:=floorExp j) (u:=h) hn _ E
      (fun q hq=>(source q (vs (uv hq))).1) eCap (fun q hq=>cover q (uv hq))
      (fun q hq=>(tall_prime (sub (vs (uv hq)))).2.2) (fun q hq=>tall_floor (sub (vs (uv hq))))
      edges big (tallMargin kp large wp uw)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at size
    have cle := (hrec q₁ (vs (uv h₁))).2
    rw [same q₁ h₁] at cle
    have := (Nat.prime_of_mem_primeFactors (edges q₁ h₁).1).two_le
    omega
  have total := Finset.card_le_mul_card_image (f:=rec) (S\A₀) (h*K) fiber
  have img : ((S\A₀).image rec).card≤K := (Finset.card_le_card maps).trans eCap
  have vCard : (S\A₀).card≤h*K*K := total.trans (Nat.mul_le_mul_left _ img)
  have count := Finset.card_sdiff_add_card_eq_card subA
  rw [sq,←Nat.mul_assoc]
  omega

open Classical in
/-- The giant tall primes. Each full-order recipient exceeds the `a`-th power of the exponent
of the source and the `(h+1)`-th power of the window. -/
noncomputable def giantSet (n j a h : ℕ) : Finset ℕ :=
  (tallSet n j).filter
    (fun q=>∀r,fullEdge n q r → (n.factorization q)^a<r ∧ (2^(j/4))^(h+1)<r)

open Classical in
/-- The tall primes with a full-order recipient `r ≤ v_q(n)^a`. -/
noncomputable def relSet (n j a : ℕ) : Finset ℕ :=
  (tallSet n j).filter (fun q=>∃r,fullEdge n q r ∧ r≤(n.factorization q)^a)

open Classical in
/-- The tall primes with a full-order recipient `r ≤ (2^(j/4))^(h+1)`. -/
noncomputable def uniSet (n j h : ℕ) : Finset ℕ :=
  (tallSet n j).filter (fun q=>∃r,fullEdge n q r ∧ r≤(2^(j/4))^(h+1))

/-- Each tall prime is giant, or it has a full-order recipient below one of the bounds. -/
theorem tall_cover (n j a h : ℕ) : tallSet n j⊆giantSet n j a h∪relSet n j a∪uniSet n j h := by
  classical
  intro q hq
  by_cases g : ∀r,fullEdge n q r → (n.factorization q)^a<r ∧ (2^(j/4))^(h+1)<r
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,g⟩))
  · push Not at g
    obtain ⟨r,edge,bad⟩ := g
    by_cases first : (n.factorization q)^a<r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,r,edge,bad first⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hq,r,edge,not_lt.mp first⟩))

theorem relSet_card {n j K a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K) (ap : 0<a)
    (large : Large K j) (thr : (16^(max 16 (a*K)))^a≤floorExp j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K) :
    (relSet n j a).card ≤ K+4*a*(4*(a*3)+1)*K^2 := by
  classical
  have sub : relSet n j a⊆tallSet n j := Finset.filter_subset ..
  exact smallRecipientCount hn kp ap large thr (relSet n j a) sub
    (fun A subA=>matching A (subA.trans sub)) (fun _ hq=>(Finset.mem_filter.mp hq).2)

theorem uniSet_card {n j K h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K) :
    (uniSet n j h).card ≤ K+h*K^2 := by
  classical
  have sub : uniSet n j h⊆tallSet n j := Finset.filter_subset ..
  exact uniformRecipientCount hn kp large (uniSet n j h) sub
    (fun A subA=>matching A (subA.trans sub)) (fun _ hq=>(Finset.mem_filter.mp hq).2)

/-- **The split of the tall primes.** Each tall prime is giant, or it is in one of the two
counts. -/
theorem tallSplit {n j K a h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K) (ap : 0<a)
    (large : Large K j) (thr : (16^(max 16 (a*K)))^a≤floorExp j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K) :
    (tallSet n j).card ≤ (giantSet n j a h).card+(K+4*a*(4*(a*3)+1)*K^2)+(K+h*K^2) := by
  have c₁ := relSet_card hn kp ap large thr matching
  have c₂ := uniSet_card (h:=h) hn kp large matching
  have union := (Finset.card_le_card (tall_cover n j a h)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- **The giant tall primes at a saturated scale.** -/
theorem saturatedGiants {n j K a h T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (ap : 0<a) (large : Large K j) (thr : (16^(max 16 (a*K)))^a≤floorExp j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (tp : 1≤T)
    (big : Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1))
    (sat : Saturated n j) :
    T < (giantSet n j a h).card+(K+4*a*(4*(a*3)+1)*K^2)+(K+h*K^2) := by
  have split := tallSplit (h:=h) hn kp ap large thr matching
  have many : T<(tallSet n j).card := by
    by_contra! few
    have size : (2^(j/4))^4≤2^j := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact unsaturated_of_fewTall tp size few big sat
  omega

#print axioms lcmRoom
#print axioms tallLcm
#print axioms indexDivisorCount
#print axioms recipientProduct
#print axioms massAtRecipients
#print axioms smallRecipientCount
#print axioms uniformRecipientCount
#print axioms tall_cover
#print axioms tallSplit
#print axioms saturatedGiants
end FableSaturatedSupply1052
