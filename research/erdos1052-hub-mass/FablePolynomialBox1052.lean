import PolynomialH3FullExponent1052
import MultiSourcePower1052

/-! Sources with one polynomially small full-order recipient and polynomially bounded local
multiplicities. The multidimensional residue box gives a uniform count.
The source primes and the prime factors of the source exponents are unrestricted. -/
namespace Erdos1052.FablePolynomialBox
open PrimitiveSmooth1052 Erdos1052.MixedBox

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

private theorem margin (t : ℕ) (lt : 16≤t) : 80*t*(2*t+1)^2 ≤ 4^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 16+(z+1)=(16+z)+1 by omega,pow_succ (4:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 4 ih)
    nlinarith only [Nat.zero_le (z^2),Nat.zero_le (z^3),Nat.zero_le z]

/-- A class of sources with one common heavy recipient `s`, multiplicities `k` that differ
by a factor of at most `D`, and a common order bound `L` cannot fill a box of side `A`. -/
theorem classRoom {s L D H A : ℕ} (U : Finset ℕ) (e k : ℕ → ℕ)
    (prime : ∀p∈U,p.Prime) (sp : s.Prime) (sOdd : s≠2) (lp : 0<L) (non : U.Nonempty)
    (positive : ∀p∈U,0<e p) (kp : ∀p∈U,0<k p)
    (dv : ∀p∈U,s^(k p)∣p^(e p)+1) (common : ∀p∈U,2*e p∣L)
    (dpos : 0<D) (hpos : 0<H)
    (power : ∀p∈U,p^(e p)≤(s^(k p))^H)
    (comparable : ∀p∈U,∀q∈U,k p≤D*k q)
    (side : ∀p∈U,A*((U.card+1)*(D*H))≤e p) :
    (A+1)^U.card ≤ L := by
  obtain ⟨p₀,h₀,least⟩ := U.exists_min_image k non
  apply Erdos1052.MultiSourceBox.rankVolume (r:=s) (k:=k p₀) (H:=D*H) U e prime sp sOdd (kp p₀ h₀) lp
    positive (fun p hp=>(pow_dvd_pow s (least p hp)).trans (dv p hp)) common (Nat.mul_pos dpos hpos) _ side
  intro p hp
  apply (power p hp).trans
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right sp.pos
  calc
    k p*H ≤ (D*k p₀)*H := Nat.mul_le_mul_right H (comparable p hp p₀ h₀)
    _ = k p₀*(D*H) := by ring

/-- The box of side `d/((4a+1)DH)` and dimension `4a` has at least `d^a` points. -/
private theorem roomArith {a J d : ℕ} (ap : 0<a) (jp : 0<J) (large : 16^(max 16 (a*J)) ≤ d) :
    d^a ≤ (d/((4*a+1)*(2^(Nat.log 16 d+1)*(8*(a*(4*Nat.log 16 d+4)+1)*J)))+1)^(4*a) := by
  let t := Nat.log 16 d
  let D := 2^(t+1)
  let H := 8*(a*(4*t+4)+1)*J
  let c := (4*a+1)*H
  let X := (4*a+1)*(D*H)
  change d^a ≤ (d/X+1)^(4*a)
  have lo : max 16 (a*J)≤t := Nat.le_log_of_pow_le (by decide) large
  have t16 : 16≤t := (le_max_left ..).trans lo
  have ajt : a*J≤t := (le_max_right ..).trans lo
  have at' : a≤t := (Nat.le_mul_of_pos_right a jp).trans ajt
  have dp : 0<d := lt_of_lt_of_le (pow_pos (by decide : 0<16) _) large
  have base : 16^t ≤ d := Nat.pow_log_le_self 16 dp.ne'
  have D4 : D^4 = 16*16^t := by
    dsimp only [D]
    rw [←pow_mul,show (t+1)*4=4*t+4 by ring,pow_add,pow_mul]
    norm_num
    ring
  have dpos : 0<D := pow_pos (by decide) _
  have hpos : 0<H := by dsimp only [H]; positivity
  have xpos : 0<X := by dsimp only [X]; positivity
  have twoC : 2*c ≤ 4^t := by
    apply le_trans _ (margin t t16)
    have one : (4*a+1)*J ≤ 5*t := by nlinarith only [ajt,Nat.le_mul_of_pos_left J ap]
    have two : a*(4*t+4)+1 ≤ (2*t+1)^2 := by nlinarith only [Nat.mul_le_mul_right (4*t+4) at']
    calc
      2*c = 16*((4*a+1)*J)*(a*(4*t+4)+1) := by dsimp only [c,H]; ring
      _ ≤ 16*(5*t)*(2*t+1)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 one) two
      _ = _ := by ring
  have fourC : 4*c^2 ≤ d := calc
    4*c^2 = (2*c)^2 := by ring
    _ ≤ (4^t)^2 := Nat.pow_le_pow_left twoC 2
    _ = 16^t := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    _ ≤ d := base
  have x4 : X^4 ≤ d^3 := calc
    X^4 = c^4*D^4 := by dsimp only [X,c]; ring
    _ = (4*c^2)^2*16^t := by rw [D4]; ring
    _ ≤ d^2*d := Nat.mul_le_mul (Nat.pow_le_pow_left fourC 2) base
    _ = d^3 := by ring
  have step : d < (d/X+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
  have all : d^a*d^(3*a) ≤ (d/X+1)^(4*a)*d^(3*a) := calc
    d^a*d^(3*a) = d^(4*a) := by rw [←pow_add]; congr 1; ring
    _ ≤ ((d/X+1)*X)^(4*a) := Nat.pow_le_pow_left step.le _
    _ = (d/X+1)^(4*a)*(X^4)^a := by rw [mul_pow,←pow_mul]
    _ ≤ (d/X+1)^(4*a)*(d^3)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x4 a)
    _ = _ := by rw [←pow_mul]
  exact Nat.le_of_mul_le_mul_right all (pow_pos dp _)

/-- Sources that share one small full-order recipient `r`. The count is uniform in `r`. -/
theorem groupCount {n J a b r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ap : 0<a)
    (W E : Finset ℕ) (mem : W⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈W,∀s,fullEdge n p s → s∈E)
    (large : ∀p∈W,(16^(max 16 (a*J)))^a ≤ n.factorization p)
    (small : ∀p∈W,fullEdge n p r ∧ r≤(n.factorization p)^a)
    (depth : ∀p∈W,∀s,fullEdge n p s →
      (p^n.factorization p+1).factorization s ≤ (n.factorization p)^b) :
    W.card ≤ 4*a*(J*(4*(a*b)+1)) := by
  classical
  by_cases non : W.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]
  obtain ⟨p₀,hp₀⟩ := non
  have rp := Nat.prime_of_mem_primeFactors (small p₀ hp₀).1.1
  have jp : 0<J := lt_of_lt_of_le (Finset.card_pos.mpr ⟨r,closed p₀ hp₀ r (small p₀ hp₀).1⟩) cap
  have existsRoot : ∃d : ℕ,r≤d^a := ⟨r,by simpa using Nat.pow_le_pow_right rp.pos ap⟩
  let d := Nat.find existsRoot
  have upper : r≤d^a := Nat.find_spec existsRoot
  let e := fun p=>n.factorization p
  have rpos : 0<r-1 := by have := rp.two_le; omega
  have dvdOrder (p : ℕ) (hp : p∈W) : 2*e p∣r-1 := orderDvdPred (small p hp).1
  have eLt (p : ℕ) (hp : p∈W) : e p<d^a := by
    have := Nat.le_of_dvd rpos (dvdOrder p hp)
    omega
  have dLe (p : ℕ) (hp : p∈W) : d≤e p := Nat.find_min' existsRoot (small p hp).2
  have dLarge : 16^(max 16 (a*J)) ≤ d :=
    ((Nat.pow_lt_pow_iff_left ap.ne').mp ((large p₀ hp₀).trans_lt (eLt p₀ hp₀))).le
  let t := Nat.log 16 d
  let D := 2^(t+1)
  let G := a*(4*t+4)+1
  let H := 8*G*J
  let B := 4*(a*b)+1
  let A := d/((4*a+1)*(D*H))
  have room : d^a ≤ (A+1)^(4*a) := roomArith ap jp dLarge
  have dHi : d<16^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1<16) d
  have D4 : D^4=16^(t+1) := by
    dsimp only [D]
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have db : 1<D := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have hpos : 0<H := by dsimp only [H,G]; positivity
  have prime (x : ℕ) (hx : x∈W) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
  have pos (x : ℕ) (hx : x∈W) : 0<e x := (prime x hx).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
  have density (p : ℕ) (hp : p∈W) : e p ≤ G*(2*e p).totient := by
    have pos2 : 0<2*e p := by have := pos p hp; omega
    have h1 : e p<(16^(t+1))^a := (eLt p hp).trans (Nat.pow_lt_pow_left dHi ap.ne')
    have h2 : (16^(t+1))^a=2^(a*(4*t+4)) := by
      rw [show (16:ℕ)=2^4 by norm_num,←pow_mul,←pow_mul]
      congr 1
      ring
    rw [h2] at h1
    have lim : 2*e p<2^(a*(4*t+4)+1) := by rw [pow_succ]; omega
    have logBound := Nat.log_lt_of_lt_pow pos2.ne' lim
    exact (show e p≤2*e p by omega).trans ((totientLoss pos2).trans
      (Nat.mul_le_mul_right _ (by dsimp only [G]; omega)))
  have pick (p : ℕ) (hp : p∈W) : ∃s k : ℕ,s∈E ∧ s.Prime ∧ s≠2 ∧
      0<k ∧ s^k∣p^(e p)+1 ∧ p^(e p)≤(s^k)^H ∧ k<D^B := by
    let targets := E.filter (fun s=>fullEdge n p s)
    have covers (s : ℕ) (hs : fullEdge n p s) : s∈targets :=
      Finset.mem_filter.mpr ⟨closed p hp s hs,hs⟩
    have cardTargets : targets.card≤J := (Finset.card_filter_le ..).trans cap
    obtain ⟨s,hs,sp,nt,k,kp,dv,sz⟩ :=
      heavyRecipient hn (mem hp) targets cardTargets covers (density p hp)
    obtain ⟨inE,edge⟩ := Finset.mem_filter.mp hs
    have count := (sp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv
    refine ⟨s,k,inE,sp,nt,kp,dv,sz,?_⟩
    calc
      k ≤ (e p)^b := count.trans (depth p hp s edge)
      _ ≤ (d^a)^b := Nat.pow_le_pow_left (eLt p hp).le b
      _ = d^(a*b) := (pow_mul ..).symm
      _ ≤ (D^4)^(a*b) := Nat.pow_le_pow_left (D4 ▸ dHi.le) _
      _ = D^(4*(a*b)) := (pow_mul ..).symm
      _ < D^(4*(a*b)+1) := Nat.pow_lt_pow_right db (Nat.lt_succ_self _)
  choose! s k spec using pick
  let tag := fun p=>(s p,Nat.log D (k p))
  have maps : W.image tag ⊆ E ×ˢ Finset.range B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨(spec p hp).1,Finset.mem_range.mpr
      (Nat.log_lt_of_lt_pow (spec p hp).2.2.2.1.ne' (spec p hp).2.2.2.2.2.2)⟩
  have comparable {i j : ℕ} (jp : 0<j) (same : Nat.log D i=Nat.log D j) : i≤D*j := by
    have hi := Nat.lt_pow_succ_log_self db i
    rw [pow_succ',same] at hi
    exact hi.le.trans (Nat.mul_le_mul_left D (Nat.pow_log_le_self D jp.ne'))
  have fiber : ∀c∈W.image tag,(W.filter (fun p=>tag p=c)).card ≤ 4*a := by
    intro c _
    by_contra! big
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq big.le
    have inW (p : ℕ) (hp : p∈U) : p∈W := (Finset.mem_filter.mp (sub hp)).1
    have sEq (p : ℕ) (hp : p∈U) : s p=c.1 := congrArg Prod.fst (Finset.mem_filter.mp (sub hp)).2
    have bin (p : ℕ) (hp : p∈U) : Nat.log D (k p)=c.2 := congrArg Prod.snd (Finset.mem_filter.mp (sub hp)).2
    have non : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₁,h₁⟩ := non
    have fill := classRoom (s:=c.1) (L:=r-1) (D:=D) (H:=H) (A:=A) U e k
      (fun p hp=>prime p (inW p hp)) (sEq p₁ h₁ ▸ (spec p₁ (inW p₁ h₁)).2.1)
      (sEq p₁ h₁ ▸ (spec p₁ (inW p₁ h₁)).2.2.1) rpos ⟨p₁,h₁⟩
      (fun p hp=>pos p (inW p hp)) (fun p hp=>(spec p (inW p hp)).2.2.2.1)
      (fun p hp=>sEq p hp ▸ (spec p (inW p hp)).2.2.2.2.1)
      (fun p hp=>dvdOrder p (inW p hp)) (by omega) hpos
      (fun p hp=>sEq p hp ▸ (spec p (inW p hp)).2.2.2.2.2.1)
      (fun p hp q hq=>comparable (spec q (inW q hq)).2.2.2.1 ((bin p hp).trans (bin q hq).symm))
      (fun p hp=>by
        rw [card]
        exact (Nat.div_mul_le_self ..).trans (dLe p (inW p hp)))
    rw [card] at fill
    have := upper.trans (room.trans fill)
    omega
  have total := Finset.card_le_mul_card_image (f:=tag) W (4*a) fiber
  have img : (W.image tag).card ≤ J*B := calc
    _ ≤ (E ×ˢ Finset.range B).card := Finset.card_le_card maps
    _ = E.card*B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cap
  exact total.trans (Nat.mul_le_mul_left _ img)

/-- Each source has one full-order recipient at most `e^a`, where `e` is its exponent.
All full-order recipients lie in a set of at most `J` primes. Each divides the source
successor with multiplicity at most `e^b`. Then at most `4a(4ab+1)J²` sources have an
exponent above the stated threshold. -/
theorem polynomialBoxCount {n J a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ap : 0<a)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (large : ∀p∈P,(16^(max 16 (a*J)))^a ≤ n.factorization p)
    (small : ∀p∈P,∃r,fullEdge n p r ∧ r≤(n.factorization p)^a)
    (depth : ∀p∈P,∀r,fullEdge n p r →
      (p^n.factorization p+1).factorization r ≤ (n.factorization p)^b) :
    P.card ≤ 4*a*(4*(a*b)+1)*J^2 := by
  classical
  choose! recipient spec using small
  have assigned (p : ℕ) (hp : p∈P) : recipient p∈E := closed p hp _ (spec p hp).1
  have fiber (r : ℕ) (_ : r∈E) : (P.filter (fun p=>recipient p=r)).card ≤ 4*a*(J*(4*(a*b)+1)) := by
    have sub : P.filter (fun p=>recipient p=r) ⊆ P := Finset.filter_subset ..
    exact groupCount hn ap _ E (sub.trans mem) cap (fun p hp=>closed p (sub hp))
      (fun p hp=>large p (sub hp))
      (fun p hp=>(Finset.mem_filter.mp hp).2 ▸ spec p (sub hp))
      (fun p hp=>depth p (sub hp))
  have counted := Finset.sum_le_sum fiber
  have partition := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=E) (g:=recipient) assigned (fun _ : ℕ=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition counted
  rw [partition] at counted
  apply counted.trans ((Nat.mul_le_mul_right _ cap).trans_eq ?_)
  ring

/-- The uniform statement with no project definition except `IsUnitaryPerfect`.
The threshold `T` and the bound `C` depend only on `a`, `b` and `J`. -/
theorem uniformPolynomialCount (a b J : ℕ) : ∃T C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    ∀E P : Finset ℕ,E.card≤J →
    (∀p∈P,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p≠1 ∧ T≤n.factorization p ∧
      (∃r : ℕ,r∈n.primeFactors ∧ r≠2 ∧ r∣p^n.factorization p+1 ∧
        orderOf (p:ZMod r)=2*n.factorization p ∧ r≤(n.factorization p)^a) ∧
      (∀r : ℕ,r∈n.primeFactors → r≠2 → r∣p^n.factorization p+1 →
        orderOf (p:ZMod r)=2*n.factorization p →
        r∈E ∧ (p^n.factorization p+1).factorization r ≤ (n.factorization p)^b)) →
    P.card≤C := by
  refine ⟨(16^(max 16 (a*J)))^a,4*a*(4*(a*b)+1)*J^2,?_⟩
  intro n hn E P cap source
  rcases Nat.eq_zero_or_pos a with rfl | ap
  · have empty : P=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨r,hr,_,_,_,le⟩ := (source p hp).2.2.2.2.1
      have := (Nat.prime_of_mem_primeFactors hr).two_le
      rw [pow_zero] at le
      omega
    simp [empty]
  · exact polynomialBoxCount hn ap P E
      (fun p hp=>Finset.mem_filter.mpr ⟨(source p hp).1,(source p hp).2.1,(source p hp).2.2.1⟩) cap
      (fun p hp r edge=>((source p hp).2.2.2.2.2 r edge.1 edge.2.1 edge.2.2.1 edge.2.2.2).1)
      (fun p hp=>(source p hp).2.2.2.1)
      (fun p hp=>by
        obtain ⟨r,hr,r2,dv,ord,le⟩ := (source p hp).2.2.2.2.1
        exact ⟨r,⟨hr,r2,dv,ord⟩,le⟩)
      (fun p hp r edge=>((source p hp).2.2.2.2.2 r edge.1 edge.2.1 edge.2.2.1 edge.2.2.2).2)

#print axioms classRoom
#print axioms groupCount
#print axioms polynomialBoxCount
#print axioms uniformPolynomialCount
end Erdos1052.FablePolynomialBox
