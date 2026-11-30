import PolynomialRecipientBranch1052
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

/-! A large local multiplicity measured against the entire source exponent forces a descending edge. -/
namespace Erdos1052.FullExponentDescent
open PrimitiveSmooth1052 Erdos1052.MixedBox

theorem rankAtLocalDepth {n G J D B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (db : 1<D)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (density : ∀p∈P, n.factorization p ≤ G*(2*n.factorization p).totient)
    (depth : ∀p∈P,∀r,fullEdge n p r → (p ^ n.factorization p + 1).factorization r < D^B)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*(8*G*J)+1)*(2*(D*(8*G*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) :
    P.card ≤ E.card*B := by
  classical
  let e := fun p=>n.factorization p
  let H := 8*G*J
  have pick (p : ℕ) (hp : p∈P) : ∃r k : ℕ,r∈E ∧ r.Prime ∧ r≠2 ∧
      0<k ∧ r^k∣p^(e p)+1 ∧ p^(e p)≤(r^k)^H ∧ k<D^B := by
    let targets := E.filter (fun r => fullEdge n p r)
    have covers (r : ℕ) (hr : fullEdge n p r) : r ∈ targets :=
      Finset.mem_filter.mpr ⟨closed p hp r hr, hr⟩
    have cardTargets : targets.card ≤ J := (Finset.card_filter_le ..).trans cap
    obtain ⟨r, hr, rp, nt, k, kp, dv, sz⟩ :=
      heavyRecipient hn (mem hp) targets cardTargets covers (density p hp)
    obtain ⟨inE, edge⟩ := Finset.mem_filter.mp hr
    have count := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv
    exact ⟨r,k,inE,rp,nt,kp,dv,sz,count.trans_lt (depth p hp r edge)⟩
  choose! r k spec using pick
  let tag := fun p=> (r p,Nat.log D (k p))
  have maps : Set.MapsTo tag P ((E ×ˢ Finset.range B : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨(spec p hp).1,Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (spec p hp).2.2.2.1.ne' (spec p hp).2.2.2.2.2.2)⟩
  have comparable {i j : ℕ} (ip : 0 < i) (jp : 0<j) (same : Nat.log D i=Nat.log D j) : i≤D*j := by
    have hi := Nat.lt_pow_succ_log_self db i
    rw [pow_succ',same] at hi
    exact hi.le.trans (Nat.mul_le_mul_left D (Nat.pow_log_le_self D jp.ne'))
  have inj : Set.InjOn tag P := by
    intro p hp q hq eq
    have same : r p=r q := congrArg Prod.fst eq
    have bin : Nat.log D (k p)=Nat.log D (k q) := congrArg Prod.snd eq
    by_contra diff
    obtain ⟨_,rp,nt,ip,pd,pm,_⟩ := spec p hp
    obtain ⟨_,_,_,jp,qd,qm,_⟩ := spec q hq
    rw [←same] at qd qm
    have prime (x : ℕ) (hx : x∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
    have pos (x : ℕ) (hx : x∈P) := (prime x hx).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
    exact (Nat.not_le_of_lt (valuationGap (prime p hp) (prime q hq) diff rp nt (pos p hp)
      (pos q hq) ip jp pd qd pm qm (comparable ip jp bin) (comparable jp ip bin.symm))) (shared p hp q hq diff)
  simpa using Finset.card_le_card_of_injOn (t:=E ×ˢ Finset.range B) tag maps inj



private theorem margin (t : ℕ) (lt : 64≤t) : 4*(16*(2*t+4)*t+1)^2 ≤ 2^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 64+(z+1)=(64+z)+1 by omega,pow_succ (2:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf
    omega

theorem manyLocalBins {n J t h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp' : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (src : ∀p∈P,n.factorization p<4^((t+1)*h))
    (rec : ∀p∈P,∀r,fullEdge n p r → (p ^ n.factorization p + 1).factorization r < 4^((t+1)*h))
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(16*(2*t+4)*(h*J)+1)*(2^(t+1)*(16*(2*t+4)*(h*J))+1) ≤
        (n.factorization p).gcd (n.factorization q)) : P.card≤(2*h)*E.card := by
  let D := 2^(t+1)
  have db : 1<D := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have sq : D^(2*h)=4^((t+1)*h) := by
    have base : D^2=4^(t+1) := by dsimp [D]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [pow_mul,base,pow_mul]
  rw [Nat.mul_comm]
  apply rankAtLocalDepth (G:=h*(2*t+4)) (J:=J) hn db P E mem cap closed _ (fun p hp r edge => sq ▸ rec p hp r edge) _
  · intro p hp
    let e := n.factorization p
    have pm := (Finset.mem_filter.mp (mem hp)).1
    have ep : 0<e := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors pm)
    have pos : 0<2*e := by omega
    have lim := Nat.mul_lt_mul_of_pos_left (src p hp) (by decide : 0<2)
    have powEq : 2*4^((t+1)*h)=2^(2*((t+1)*h)+1) := by rw [pow_succ' (2:ℕ) (2*((t+1)*h)),pow_mul (2:ℕ) 2 ((t+1)*h)]; norm_num
    rw [powEq] at lim
    have logBound := Nat.log_lt_of_lt_pow pos.ne' lim
    exact (show e≤2*e by omega).trans ((totientLoss pos).trans
      (Nat.mul_le_mul_right _ (by change Nat.log 2 (2*e) < _ at logBound; nlinarith : Nat.log 2 (2*e)+1≤h*(2*t+4))))
  · intro p hp q hq ne
    apply le_trans _ (shared p hp q hq ne)
    dsimp [D]
    ring_nf
    omega

/-- If all source exponents and local recipient multiplicities are at most d^h, any collection whose
exponents have pairwise gcd at least d has at most 2h sources per permitted recipient.
The source primes and their relative sizes are unrestricted. -/
theorem polynomialLocalDepthRank {n J d h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (src : ∀p∈P,n.factorization p≤d^h) (rec : ∀p∈P,∀r,fullEdge n p r → (p ^ n.factorization p + 1).factorization r ≤ d^h)
    (common : ∀p∈P,∀q∈P,p≠q → d≤(n.factorization p).gcd (n.factorization q))
    (large : 4^(max 64 (h*J)) ≤ d) : P.card≤(2*h)*E.card := by
  let t := Nat.log 4 d
  have lo : max 64 (h*J)≤t := Nat.le_log_of_pow_le (by decide) large
  have dp : d≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0<4) _) large).ne'
  have base : 4^t ≤ d := Nat.pow_log_le_self 4 dp
  have high := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<4) d) hh.ne'
  change d^h<(4^(t+1))^h at high
  rw [←pow_mul] at high
  apply manyLocalBins hn hh P E mem cap closed (fun p hp=>(src p hp).trans_lt high)
    (fun p hp r edge => (rec p hp r edge).trans_lt high) _
  intro p hp q hq ne
  apply le_trans _ (base.trans (common p hp q hq ne))
  let b := 16*(2*t+4)*(h*J)
  have jt : h*J≤t := le_trans (le_max_right ..) lo
  have coeff : 4*(b+1)^2 ≤ 2^t := by
    apply le_trans _ (margin t ((le_max_left ..).trans lo))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ jt) 1) 2)
  have pos : 1≤2^t := Nat.one_le_pow' _ _
  change 2*(b+1)*(2^(t+1)*b+1) ≤ 4^t
  calc
    _ ≤ 4*(b+1)^2*2^t := by rw [pow_succ']; nlinarith only [Nat.mul_le_mul_left (b+1) pos]
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ coeff
    _ = 4^t := by rw [←Nat.mul_pow]



private theorem orderDvdPred {n p r : ℕ} (edge : fullEdge n p r) :
    2*n.factorization p ∣ r-1 := by
  have rp := Nat.prime_of_mem_primeFactors edge.1
  let : Fact r.Prime := ⟨rp⟩
  have ep : n.factorization p≠0 := by
    intro z
    have dv := edge.2.2.1
    rw [z,pow_zero] at dv
    exact edge.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have nr : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p ep))).mp edge.2.2.1)
  rw [←edge.2.2.2]
  exact ZMod.orderOf_dvd_card_sub_one (fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z))

/-- Only h large distinct prime divisors can each have h-th power at least r. -/
private theorem fewLabels {r h : ℕ} (rp : r.Prime) :
    (((r-1).primeFactors.filter (fun l=>r≤l^h)).card)≤h := by
  let F := (r-1).primeFactors.filter (fun l=>r≤l^h)
  change F.card≤h
  by_cases non : F.Nonempty
  · let a := F.min' non
    have m := F.min'_mem non
    have ap := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp m).1
    have low : a^F.card ≤ ∏x∈F,x := by
      simpa using Finset.prod_le_prod' (s:=F) (f:=fun _=>a) (g:=id) (fun x hx=>F.min'_le x hx)
    have dv := (Finset.prod_dvd_prod_of_subset F (r-1).primeFactors id (Finset.filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd (r-1))
    have lim := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) dv
    have upper : r≤a^h := (Finset.mem_filter.mp m).2
    exact (Nat.pow_lt_pow_iff_right ap.one_lt).mp (low.trans_lt (lim.trans_lt (by have := rp.pos; omega : r-1<a^h))) |>.le
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

/-- If each source exponent has a large prime factor l, one full-order recipient is
at most l^h, and every full-order recipient divides the source successor with multiplicity at most l^h, then the total
number of sources is bounded uniformly, even when the witnesses l differ. -/
theorem polynomialLocalCount {n J h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (witness : ∀p∈P,∃l∈(n.factorization p).primeFactors,
      4^(max 64 (h*J)) ≤ l ∧ (∃r,fullEdge n p r ∧ r≤l^h) ∧
      ∀s,fullEdge n p s → (p ^ n.factorization p + 1).factorization s ≤ l^h) :
    P.card≤2*h^2*J^2 := by
  classical
  choose! label data using witness
  let U := P.image label
  let F := fun r : ℕ=>(r-1).primeFactors.filter (fun l=>r≤l^h)
  let T := E∩n.primeFactors
  have cover : U⊆T.biUnion F := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨ml,_,⟨r,edge,small⟩,_⟩ := data p hp
    have dr := ((Nat.dvd_of_mem_primeFactors ml).trans (dvd_mul_left _ 2)).trans (orderDvdPred edge)
    have rp := Nat.prime_of_mem_primeFactors edge.1
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_inter.mpr ⟨closed p hp r edge,edge.1⟩,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ml,dr,by have:=rp.two_le; omega⟩,small⟩⟩
  have cu : U.card ≤ J*h := calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑r∈T,(F r).card := Finset.card_biUnion_le
    _ ≤ ∑_r∈T,h := Finset.sum_le_sum (fun r hr=>fewLabels (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).2))
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_left).trans cap)
  have fiber (l : ℕ) (hl : l∈U) : (P.filter (fun p=>label p=l)).card ≤ (2*h)*J := by
    obtain ⟨p₀,h₀,eq₀⟩ := Finset.mem_image.mp hl
    let Q := P.filter (fun p=>label p=l)
    have sub : Q⊆P := Finset.filter_subset _ _
    have seen (p : ℕ) (hp : p∈Q) : l∈(n.factorization p).primeFactors ∧
        (∃r,fullEdge n p r ∧ r≤l^h) ∧ ∀s,fullEdge n p s → (p ^ n.factorization p + 1).factorization s ≤ l^h := by
      obtain ⟨ml,_,sm,sh⟩ := data p (sub hp)
      rw [←(Finset.mem_filter.mp hp).2]
      exact ⟨ml,sm,sh⟩
    apply (polynomialLocalDepthRank (h:=h) (d:=l) hn hh Q E (sub.trans mem) cap ?_ ?_ ?_ ?_ ?_).trans
      (Nat.mul_le_mul_left _ cap)
    · intro p hp r ed
      exact closed p (sub hp) r ed
    · intro p hp
      obtain ⟨r,ed,sm⟩ := (seen p hp).2.1
      have rp := Nat.prime_of_mem_primeFactors ed.1
      have le := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) (orderDvdPred ed)
      omega
    · intro p hp r edge
      exact (seen p hp).2.2 r edge
    · intro p hp q hq _
      have de := Nat.dvd_of_mem_primeFactors (seen p hp).1
      have df := Nat.dvd_of_mem_primeFactors (seen q hq).1
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (seen p hp).1).2.2))
        (Nat.dvd_gcd de df)
    · exact eq₀ ▸ (data p₀ h₀).2.1
  have counted := Finset.sum_le_sum fiber
  have partition := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=U) (g:=label)
    (fun p hp=>Finset.mem_image_of_mem label hp) (fun _ : ℕ=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition counted
  rw [partition] at counted
  apply counted.trans ((Nat.mul_le_mul_right _ cu).trans_eq ?_)
  ring



/-- A valuation larger than the square of the source exponent bound forces
the source prime above a high power of its recipient. -/
theorem sourceAboveRecipient {p r e t : ℕ} (rp : r.Prime) (rOdd : r ≠ 2) (bounded : e ≤ t)
    (deep : t^2 < (p^e+1).factorization r) : r^t < p := by
  by_contra! small
  have dv := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (p^e))).mpr
    (show t^2+1 ≤ (p^e+1).factorization r by omega)
  have lower := Nat.le_of_dvd (Nat.succ_pos _) dv
  have upper : p^e ≤ r^(t^2) := by
    apply (Nat.pow_le_pow_left small e).trans
    rw [←pow_mul, pow_two]
    exact Nat.pow_le_pow_right rp.pos (Nat.mul_le_mul_left _ bounded)
  rw [pow_succ] at lower
  have three : 3 ≤ r := by have := rp.two_le; omega
  have mult := Nat.mul_le_mul_left (r^(t^2)) three
  have one : 0 < r^(t^2) := pow_pos rp.pos _
  omega

/-- A witness whose full-order recipient primes all exceed a chosen power. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → l ^ b < r)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

/-- A witness with a full-order recipient of multiplicity above a chosen power in its successor. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∃ r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
          orderOf (p : ZMod r) = 2 * n.factorization p ∧ (n.factorization p) ^ b < (p ^ n.factorization p + 1).factorization r ∧ r ^ ((n.factorization p) ^ b) < p)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H3 := by
  classical
  intro largePrimes largePowers J
  obtain ⟨b₁, M₁, C₁, h₁⟩ := largePrimes J
  obtain ⟨b₂, M₂, C₂, h₂⟩ := largePowers J
  let h := max 1 (max b₁ b₂)
  let lift := h * (b₂ + 1)
  let depthPower := 2 * lift
  let M := max (max M₁ M₂) (4 ^ max 64 (depthPower * J))
  refine ⟨M, C₁ + C₂ + 2 * depthPower^2 * J^2, ?_⟩
  intro n hn hs E P cap source
  have labels (p : ℕ) (hp : p ∈ P) := (source p hp).2.2.2.1
  choose! label data using labels
  let A := P.filter (fun p => ∀ r, fullEdge n p r → (label p)^h < r)
  let B := (P \ A).filter (fun p => ∃ r, fullEdge n p r ∧ (label p)^depthPower < (p ^ n.factorization p + 1).factorization r)
  let Q := (P \ A) \ B
  have aSub : A ⊆ P := Finset.filter_subset .. 
  have bSub : B ⊆ P \ A := Finset.filter_subset ..
  have qSub : Q ⊆ P \ A := Finset.sdiff_subset
  have leftPow (p : ℕ) (hp : p ∈ P) (b : ℕ) (hb : b ≤ h) :
      (label p)^b ≤ (label p)^h :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (data p hp).1).pos hb
  have hPos : 0 < h := by dsimp [h]; omega
  have hLift : h ≤ lift := by
    dsimp [lift]; rw [Nat.mul_add, Nat.mul_one]; omega
  have powLe (p : ℕ) (hp : p ∈ P) : (label p)^h ≤ (label p)^depthPower :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (data p hp).1).pos (by dsimp [depthPower]; omega)
  have aCount : A.card ≤ C₁ := by
    apply h₁ n hn hs E A cap
    intro p hp
    have hpP := aSub hp
    rcases source p hpP with ⟨pn, oddp, rep, _, closed⟩
    refine ⟨pn, oddp, rep, ⟨label p, (data p hpP).1, ?_, ?_⟩, closed⟩
    · have := (data p hpP).2
      dsimp [M] at this
      omega
    · intro r hr oddr dvd ord
      exact (leftPow p hpP b₁ (by dsimp [h]; omega)).trans_lt
        ((Finset.mem_filter.mp hp).2 r ⟨hr, oddr, dvd, ord⟩)
  have bCount : B.card ≤ C₂ := by
    apply h₂ n hn hs E B cap
    intro p hp
    have hpP := (Finset.mem_sdiff.mp (bSub hp)).1
    rcases source p hpP with ⟨pn, oddp, rep, _, closed⟩
    obtain ⟨r, edge, large⟩ := (Finset.mem_filter.mp hp).2
    have small : ∃ s, fullEdge n p s ∧ s ≤ (label p)^h := by
      by_contra! none
      exact (Finset.mem_sdiff.mp (bSub hp)).2 (Finset.mem_filter.mpr ⟨hpP, none⟩)
    obtain ⟨s, es, ringBound⟩ := small
    have sp := Nat.prime_of_mem_primeFactors es.1
    have eBound : n.factorization p ≤ (label p)^h := by
      have div := Nat.le_of_dvd (show 0 < s - 1 by have := sp.two_le; omega) (orderDvdPred es)
      omega
    have lp := (Nat.prime_of_mem_primeFactors (data p hpP).1).pos
    have powerEq : ((label p)^lift)^2 = (label p)^depthPower := by
      rw [←pow_mul]; simp [depthPower, Nat.mul_comm]
    have rp := Nat.prime_of_mem_primeFactors edge.1
    have eLift := eBound.trans (Nat.pow_le_pow_right lp hLift)
    have rise := sourceAboveRecipient rp edge.2.1 eLift (powerEq ▸ large)
    have lePower : (n.factorization p)^b₂ ≤ (label p)^lift := calc
      _ ≤ ((label p)^h)^b₂ := Nat.pow_le_pow_left eBound _
      _ ≤ _ := by
        rw [←pow_mul]
        exact Nat.pow_le_pow_right lp (Nat.mul_le_mul_left h (by omega))
    have liftDepth : (label p)^lift ≤ (label p)^depthPower :=
      Nat.pow_le_pow_right lp (by dsimp [depthPower]; omega)
    refine ⟨pn, oddp, rep, ⟨label p, (data p hpP).1, ?_, r, edge.1, edge.2.1,
      edge.2.2.1, edge.2.2.2, (lePower.trans liftDepth).trans_lt large,
      (Nat.pow_le_pow_right rp.pos lePower).trans_lt rise⟩, closed⟩
    have := (data p hpP).2
    dsimp [M] at this
    omega
  have qCount : Q.card ≤ 2 * depthPower^2 * J^2 := by
    refine polynomialLocalCount hn (show 0 < depthPower by dsimp [depthPower]; omega) Q E ?_ cap ?_ ?_
    · intro p hp
      rcases source p (Finset.mem_sdiff.mp (qSub hp)).1 with ⟨pn, oddp, rep, _⟩
      exact Finset.mem_filter.mpr ⟨pn, oddp, rep⟩
    · intro p hp r edge
      exact (source p (Finset.mem_sdiff.mp (qSub hp)).1).2.2.2.2 r edge.1 edge.2.1 edge.2.2.1 edge.2.2.2
    · intro p hp
      have hpPA := qSub hp
      have hpP := (Finset.mem_sdiff.mp hpPA).1
      refine ⟨label p, (data p hpP).1, ?_, ?_, ?_⟩
      · have := (data p hpP).2
        dsimp [M] at this
        omega
      · by_contra! none
        exact (Finset.mem_sdiff.mp hpPA).2 (Finset.mem_filter.mpr ⟨hpP, fun r edge => (powLe p hpP).trans_lt (none r edge)⟩)
      · intro r edge
        by_contra! big
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpPA, r, edge, big⟩)
  have ca := Finset.card_sdiff_add_card_eq_card aSub
  have cb := Finset.card_sdiff_add_card_eq_card bSub
  change Q.card + B.card = (P \ A).card at cb
  omega

#print axioms main
end Erdos1052.FullExponentDescent
