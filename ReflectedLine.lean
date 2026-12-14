import Std.Tactic

namespace TightBudget.ReflectedLine

/-- A transition from the first set to the next point of the second set. -/
def Arc (P Q : Nat → Prop) (i : Nat) : Prop :=
  P i ∧ Q (i + 1)

/-- An uncovered point of the reflected line. -/
def Gap (P Q : Nat → Prop) (i : Nat) : Prop :=
  ¬ P i ∧ ¬ Q i

/-- Each arc is blocked by every common point of the two sets. -/
def Blocked (P Q : Nat → Prop) (b : Nat) : Prop :=
  ∀ z i, P z → Q z → i < b → Arc P Q i → z = i ∨ z = i + 1

/-- With no transition, a covered interval beginning in P stays in P. -/
theorem stays_in_first
    {P Q : Nat → Prop} {a b : Nat}
    (leftP : P a)
    (cover : ∀ i, a ≤ i → i ≤ b → P i ∨ Q i)
    (noArc : ∀ i, a ≤ i → i < b → ¬ Arc P Q i) :
    ∀ c, a ≤ c → c ≤ b → P c := by
  intro c
  induction c with
  | zero =>
    intro hac _
    have ha : a = 0 := by omega
    simpa [ha] using leftP
  | succ c ih =>
    intro hac hcb
    by_cases ha : a ≤ c
    · have hc : c < b := by omega
      have prev := ih ha (Nat.le_of_lt hc)
      rcases cover (c + 1) hac hcb with here | here
      · exact here
      · exact False.elim (noArc c ha hc ⟨prev, here⟩)
    · have heq : a = c + 1 := by omega
      simpa [heq] using leftP

/-- A covered path with different endpoints has an adjacent transition. -/
theorem transition_of_cover
    {P Q : Nat → Prop} {a b : Nat}
    (hab : a < b) (leftP : P a) (rightQ : Q b)
    (cover : ∀ i, a ≤ i → i ≤ b → P i ∨ Q i) :
    ∃ i, a ≤ i ∧ i < b ∧ Arc P Q i := by
  classical
  by_cases existsArc : ∃ i, a ≤ i ∧ i < b ∧ Arc P Q i
  · exact existsArc
  · have noArc : ∀ i, a ≤ i → i < b → ¬ Arc P Q i := by
      intro i hai hib hi
      exact existsArc ⟨i, hai, hib, hi⟩
    have hlo : a ≤ b - 1 := by omega
    have hhi : b - 1 < b := by omega
    have hP := stays_in_first leftP cover noArc (b - 1) hlo (Nat.le_of_lt hhi)
    have hQ : Q (b - 1 + 1) := by
      rw [show b - 1 + 1 = b by omega]
      exact rightQ
    exact False.elim (noArc (b - 1) hlo hhi ⟨hP, hQ⟩)

/-- If such a transition is forbidden, the path must contain a gap. -/
theorem gap_of_no_transition
    {P Q : Nat → Prop} {a b : Nat}
    (hab : a < b) (leftP : P a) (rightQ : Q b)
    (noArc : ∀ i, a ≤ i → i < b → ¬ Arc P Q i) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ Gap P Q i := by
  classical
  by_cases existsGap : ∃ i, a ≤ i ∧ i ≤ b ∧ Gap P Q i
  · exact existsGap
  · have cover : ∀ i, a ≤ i → i ≤ b → P i ∨ Q i := by
      intro i hai hib
      by_cases hP : P i
      · exact Or.inl hP
      · by_cases hQ : Q i
        · exact Or.inr hQ
        · exact False.elim (existsGap ⟨i, hai, hib, ⟨hP, hQ⟩⟩)
    obtain ⟨i, hai, hib, hi⟩ := transition_of_cover hab leftP rightQ cover
    exact False.elim (noArc i hai hib hi)

/-- With one common point and no gaps, a blocked line is split at that point. -/
theorem singleton_common_split
    {P Q : Nat → Prop} {b z : Nat}
    (leftP : P 0) (rightQ : Q b)
    (cover : ∀ i, i ≤ b → P i ∨ Q i)
    (commonP : P z) (commonQ : Q z)
    (uniqueCommon : ∀ i, i ≤ b → P i → Q i → i = z)
    (blocked : Blocked P Q b) :
    (∀ x, x < z → x ≤ b → P x ∧ ¬ Q x) ∧
    (∀ x, z < x → x ≤ b → Q x ∧ ¬ P x) := by
  constructor
  · intro x hxz hxb
    have noQ : ¬ Q x := by
      intro hQ
      by_cases hx : x = 0
      · subst x
        have hz := uniqueCommon 0 (Nat.zero_le b) leftP hQ
        omega
      · have hxpos : 0 < x := by omega
        have coverLeft : ∀ i, 0 ≤ i → i ≤ x → P i ∨ Q i := by
          intro i _ hix
          exact cover i (Nat.le_trans hix hxb)
        obtain ⟨i, _, hix, hi⟩ := transition_of_cover hxpos leftP hQ coverLeft
        have hib : i < b := by omega
        have hblock := blocked z i commonP commonQ hib hi
        omega
    exact ⟨(cover x hxb).resolve_right noQ, noQ⟩
  · intro x hzx hxb
    have noP : ¬ P x := by
      intro hP
      by_cases hx : x = b
      · subst x
        have hz := uniqueCommon b (Nat.le_refl b) hP rightQ
        omega
      · have hxlt : x < b := by omega
        have coverRight : ∀ i, x ≤ i → i ≤ b → P i ∨ Q i := by
          intro i _ hib
          exact cover i hib
        obtain ⟨i, hxi, hib, hi⟩ := transition_of_cover hxlt hP rightQ coverRight
        have hblock := blocked z i commonP commonQ hib hi
        omega
    exact ⟨(cover x hxb).resolve_left noP, noP⟩

/-- Two common points must be consecutive and fix the location of every arc. -/
theorem two_common_fix_arc
    {P Q : Nat → Prop} {b z w i : Nat}
    (blocked : Blocked P Q b)
    (hzw : z < w) (zP : P z) (zQ : Q z) (wP : P w) (wQ : Q w)
    (hib : i < b) (arc : Arc P Q i) :
    i = z ∧ w = z + 1 := by
  have hz := blocked z i zP zQ hib arc
  have hw := blocked w i wP wQ hib arc
  omega

/-- Two common points in a blocked line with at most one gap touch an endpoint. -/
theorem two_common_touch_endpoint
    {P Q : Nat → Prop} {b z w : Nat}
    (leftP : P 0) (rightQ : Q b)
    (hzw : z < w) (hwb : w ≤ b)
    (zP : P z) (zQ : Q z) (wP : P w) (wQ : Q w)
    (blocked : Blocked P Q b)
    (oneGap : ∀ i j, i ≤ b → j ≤ b → Gap P Q i → Gap P Q j → i = j) :
    z = 0 ∨ w = b := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · by_cases hw : w = b
    · exact Or.inr hw
    · have hpos : 0 < z := by omega
      have hlt : w < b := by omega
      have leftNoArc : ∀ i, 0 ≤ i → i < z → ¬ Arc P Q i := by
        intro i _ hiz hi
        have hib : i < b := by omega
        have hfix := two_common_fix_arc blocked hzw zP zQ wP wQ hib hi
        omega
      have rightNoArc : ∀ i, w ≤ i → i < b → ¬ Arc P Q i := by
        intro i hwi hib hi
        have hfix := two_common_fix_arc blocked hzw zP zQ wP wQ hib hi
        omega
      obtain ⟨i, _, hiz, hi⟩ := gap_of_no_transition hpos leftP zQ leftNoArc
      obtain ⟨j, hwj, hjb, hj⟩ := gap_of_no_transition hlt wP rightQ rightNoArc
      have hib : i ≤ b := by omega
      have heq := oneGap i j hib hjb hi hj
      omega

end TightBudget.ReflectedLine


namespace TightBudget.ReflectedLine

/-- Count the true positions in a Boolean predicate on [0,n). -/
def tally (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => tally P n + (if P n then 1 else 0)

theorem tally_partition (P Q : Nat → Bool) (n : Nat) :
    tally P n + tally Q n + tally (fun i => !(P i || Q i)) n =
      n + tally (fun i => P i && Q i) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    cases hP : P n <;> cases hQ : Q n <;> simp [tally, hP, hQ] at ih ⊢ <;> omega

theorem tally_or_le (P Q : Nat → Bool) (n : Nat) :
    tally (fun i => P i || Q i) n ≤ tally P n + tally Q n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    cases hP : P n <;> cases hQ : Q n <;> simp [tally, hP, hQ] at ih ⊢ <;> omega

theorem tally_mono {P Q : Nat → Bool} {n : Nat}
    (implication : ∀ i, i < n → P i = true → Q i = true) :
    tally P n ≤ tally Q n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have previous : tally P n ≤ tally Q n :=
      ih (fun i hin hp => implication i (by omega) hp)
    by_cases hp : P n = true
    · have hq := implication n (by omega) hp
      simp [tally, hp, hq, previous]
    · cases hq : Q n <;> simp [tally, hp, hq] <;> omega

theorem tally_congr {P Q : Nat → Bool} {n : Nat}
    (agreement : ∀ i, i < n → P i = Q i) :
    tally P n = tally Q n := by
  apply Nat.le_antisymm
  · apply tally_mono
    intro i hi hp
    rwa [← agreement i hi]
  · apply tally_mono
    intro i hi hp
    rwa [agreement i hi]

theorem tally_pos_iff (P : Nat → Bool) (n : Nat) :
    0 < tally P n ↔ ∃ i, i < n ∧ P i = true := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    by_cases hP : P n = true
    · constructor
      · intro _
        exact ⟨n, by omega, hP⟩
      · intro _
        simp [tally, hP]
    · constructor
      · intro h
        simp [tally, hP] at h
        obtain ⟨i, hi, hit⟩ := ih.mp h
        exact ⟨i, by omega, hit⟩
      · rintro ⟨i, hi, hit⟩
        have hne : i ≠ n := by
          intro heq
          exact hP (heq ▸ hit)
        have previous := ih.mpr ⟨i, by omega, hit⟩
        simpa [tally, hP] using previous

theorem tally_two_hits {P : Nat → Bool} {n i j : Nat}
    (hi : i < n) (hj : j < n) (different : i ≠ j)
    (hitI : P i = true) (hitJ : P j = true) :
    2 ≤ tally P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hI : i = n
    · have hj' : j < n := by omega
      have pos := (tally_pos_iff P n).mpr ⟨j, hj', hitJ⟩
      subst i
      simp [tally, hitI]
      omega
    · by_cases hJ : j = n
      · have hi' : i < n := by omega
        have pos := (tally_pos_iff P n).mpr ⟨i, hi', hitI⟩
        subst j
        simp [tally, hitJ]
        omega
      · have prev := ih (by omega) (by omega)
        simp [tally]
        omega

theorem tally_single (n z : Nat) :
    tally (fun i => decide (i = z)) n = if z < n then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    by_cases h : z < n
    · have hne : n ≠ z := by omega
      have h' : z < n + 1 := by omega
      simp [tally, ih, h, h', hne]
    · by_cases h' : z < n + 1
      · have heq : n = z := by omega
        subst z
        have ih0 : tally (fun i => decide (i = n)) n = 0 := by simpa using ih
        simp [tally, ih0]
      · have hne : n ≠ z := by omega
        simp [tally, ih, h, h', hne]

theorem tally_prefix (n z : Nat) :
    tally (fun i => decide (i < z)) n = min n z := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    by_cases h : n < z
    · have hn : n ≤ z := by omega
      have hs : n + 1 ≤ z := by omega
      simp [tally, ih, h, Nat.min_eq_left hn, Nat.min_eq_left hs]
    · have hn : z ≤ n := by omega
      have hs : z ≤ n + 1 := by omega
      simp [tally, ih, h, Nat.min_eq_right hn, Nat.min_eq_right hs]

end TightBudget.ReflectedLine




namespace TightBudget.ReflectedLine

/-- Exact structural alternatives for a blocked reflected line of the two top sums.
    Each set has k positions, and the ambient path has 2k-1 positions.
    The first alternative is the shared-midpoint split. In the other alternatives
    a single set contains both points nearest one endpoint. -/
theorem blocked_classification
    {P Q : Nat → Bool} {b k : Nat}
    (length : b + 2 = 2 * k)
    (pCount : tally P (b + 1) = k) (qCount : tally Q (b + 1) = k)
    (pLeft : P 0 = true) (qRight : Q b = true)
    (hasArc : ∃ i, i < b ∧ P i = true ∧ Q (i + 1) = true)
    (blocked : Blocked (fun i => P i = true) (fun i => Q i = true) b) :
    (∀ j, j ≤ b → (P j = true ↔ j < k) ∧ (Q j = true ↔ k - 1 ≤ j)) ∨
      (P (b - 1) = true ∧ P b = true) ∨ (Q 0 = true ∧ Q 1 = true) := by
  classical
  let common : Nat → Bool := fun j => P j && Q j
  let gap : Nat → Bool := fun j => !(P j || Q j)
  have commonIff (j : Nat) : common j = true ↔ P j = true ∧ Q j = true := by
    simp [common]
  have gapIff (j : Nat) :
      gap j = true ↔ Gap (fun i => P i = true) (fun i => Q i = true) j := by
    simp [gap, Gap]
  have counts : tally common (b + 1) = tally gap (b + 1) + 1 := by
    have h := tally_partition P Q (b + 1)
    change tally P (b+1) + tally Q (b+1) + tally gap (b+1) =
      (b+1) + tally common (b+1) at h
    rw [pCount, qCount] at h
    omega

  obtain ⟨i, hib, iP, nextQ⟩ := hasArc
  let atI : Nat → Bool := fun j => decide (j = i)
  let atNext : Nat → Bool := fun j => decide (j = i + 1)
  have commonAtArc : ∀ j, j < b + 1 → common j = true → (atI j || atNext j) = true := by
    intro j _ hit
    obtain ⟨jP,jQ⟩ := (commonIff j).mp hit
    rcases blocked j i jP jQ hib ⟨iP, nextQ⟩ with here | here
    · simp [atI, here]
    · simp [atNext, here]
  have commonUpper : tally common (b + 1) ≤ 2 := by
    have h1 := tally_mono commonAtArc
    have h2 := tally_or_le atI atNext (b + 1)
    have h3 : tally atI (b + 1) ≤ 1 := by
      simp [atI, tally_single, show i < b+1 by omega]
    have h4 : tally atNext (b + 1) ≤ 1 := by
      simp [atNext, tally_single, show i+1 < b+1 by omega]
    omega

  have pos : 0 < tally common (b + 1) := by omega
  obtain ⟨z, hzb, zCommon⟩ := (tally_pos_iff common (b + 1)).mp pos
  obtain ⟨zP,zQ⟩ := (commonIff z).mp zCommon
  by_cases other : ∃ w, w < b + 1 ∧ common w = true ∧ w ≠ z
  · obtain ⟨w, hwb, wCommon, hwz⟩ := other
    obtain ⟨wP,wQ⟩ := (commonIff w).mp wCommon
    have oneGap : ∀ x y, x ≤ b → y ≤ b →
        Gap (fun j => P j = true) (fun j => Q j = true) x →
        Gap (fun j => P j = true) (fun j => Q j = true) y → x = y := by
      intro x y hxb hyb xGap yGap
      by_cases same : x = y
      · exact same
      · have h := tally_two_hits (show x < b+1 by omega) (show y < b+1 by omega)
          same ((gapIff x).mpr xGap) ((gapIff y).mpr yGap)
        omega
    have atEnd {u v : Nat} (huv : u < v) (hvb : v ≤ b)
        (uP : P u = true) (uQ : Q u = true) (vP : P v = true) (vQ : Q v = true) :
        (P (b - 1) = true ∧ P b = true) ∨ (Q 0 = true ∧ Q 1 = true) := by
      have consecutive := (two_common_fix_arc blocked huv uP uQ vP vQ hib ⟨iP,nextQ⟩).2
      rcases two_common_touch_endpoint pLeft qRight huv hvb uP uQ vP vQ blocked oneGap
        with h0 | hb
      · right
        have h1 : v = 1 := by omega
        exact ⟨h0 ▸ uQ, h1 ▸ vQ⟩
      · left
        have h1 : u = b-1 := by omega
        exact ⟨h1 ▸ uP, hb ▸ vP⟩
    right
    by_cases hzw : z < w
    · exact atEnd hzw (by omega) zP zQ wP wQ
    · exact atEnd (show w < z by omega) (by omega) wP wQ zP zQ
  · have uniqueCommon : ∀ j, j ≤ b → P j = true → Q j = true → j = z := by
      intro j hj jP jQ
      by_cases eq : j = z
      · exact eq
      · exact False.elim (other ⟨j, by omega, (commonIff j).mpr ⟨jP,jQ⟩, eq⟩)
    have commonAtZ : ∀ j, j < b+1 → common j = true → decide (j = z) = true := by
      intro j hj hit
      obtain ⟨jP,jQ⟩ := (commonIff j).mp hit
      simp [uniqueCommon j (by omega) jP jQ]
    have commonUpperOne : tally common (b+1) ≤ 1 := by
      simpa [tally_single, hzb] using tally_mono commonAtZ
    have coverage : ∀ j, j ≤ b → P j = true ∨ Q j = true := by
      intro j hj
      by_cases jP : P j = true
      · exact Or.inl jP
      · by_cases jQ : Q j = true
        · exact Or.inr jQ
        · have h := (tally_pos_iff gap (b+1)).mpr
            ⟨j, by omega, (gapIff j).mpr ⟨jP,jQ⟩⟩
          omega
    obtain ⟨leftPart,rightPart⟩ :=
      singleton_common_split pLeft qRight coverage zP zQ uniqueCommon blocked
    have PCut (j : Nat) (hjb : j ≤ b) : P j = true ↔ j < z + 1 := by
      constructor
      · intro jP
        by_cases hjz : j ≤ z
        · omega
        · exact False.elim ((rightPart j (by omega) hjb).2 jP)
      · intro hjz
        by_cases eq : j = z
        · exact eq ▸ zP
        · exact (leftPart j (by omega) hjb).1
    have countAsPrefix : tally P (b+1) = z+1 := by
      have pEquals : ∀ j, j < b+1 → P j = decide (j < z+1) := by
        intro j hj
        by_cases cut : j < z+1
        · simp [cut, (PCut j (by omega)).mpr cut]
        · cases eq : P j
          · simp [cut]
          · exact False.elim (cut ((PCut j (by omega)).mp eq))
      rw [tally_congr pEquals, tally_prefix, Nat.min_eq_right (by omega)]
    have zk : z+1 = k := by omega
    left
    intro j hj
    constructor
    · simpa [zk] using PCut j hj
    · constructor
      · intro jQ
        by_cases hzj : z ≤ j
        · omega
        · exact False.elim ((leftPart j (by omega) hj).2 jQ)
      · intro hkj
        by_cases eq : j = z
        · exact eq ▸ zQ
        · exact (rightPart j (by omega) hj).1

end TightBudget.ReflectedLine


namespace TightBudget.ReflectedLine

/-- A top common point disjoint from an adjacent next-sum arc. -/
def DisjointPair (P Q : Nat → Bool) (b : Nat) : Prop :=
  ∃ z i, P z = true ∧ Q z = true ∧ i < b ∧ P i = true ∧
    Q (i + 1) = true ∧ z ≠ i ∧ z ≠ i + 1

/-- The two high edges exist as soon as the three obstructing structures are excluded. -/
theorem exists_disjoint_pair
    {P Q : Nat → Bool} {b k : Nat}
    (length : b + 2 = 2 * k)
    (pCount : tally P (b + 1) = k) (qCount : tally Q (b + 1) = k)
    (pLeft : P 0 = true) (qRight : Q b = true)
    (hasArc : ∃ i, i < b ∧ P i = true ∧ Q (i + 1) = true)
    (notMidpoint : ¬ ∀ j, j ≤ b → (P j = true ↔ j < k) ∧ (Q j = true ↔ k - 1 ≤ j))
    (notRightPair : ¬ (P (b - 1) = true ∧ P b = true))
    (notLeftPair : ¬ (Q 0 = true ∧ Q 1 = true)) :
    DisjointPair P Q b := by
  classical
  by_cases good : DisjointPair P Q b
  · exact good
  · have blocked : Blocked (fun i => P i = true) (fun i => Q i = true) b := by
      intro z i zP zQ hib hi
      by_cases h : z = i
      · exact Or.inl h
      · by_cases h' : z = i+1
        · exact Or.inr h'
        · exact False.elim (good ⟨z,i,zP,zQ,hib,hi.1,hi.2,h,h'⟩)
    rcases blocked_classification length pCount qCount pLeft qRight hasArc blocked
      with mid | rightPair | leftPair
    · exact False.elim (notMidpoint mid)
    · exact False.elim (notRightPair rightPair)
    · exact False.elim (notLeftPair leftPair)

/-- Complementary sets with no successive Q-to-P transition split into a
    P prefix and a Q suffix. This is the degenerate short-row argument. -/
theorem complementary_split
    {P Q : Nat → Bool} {n k : Nat}
    (pCount : tally P n = k)
    (cover : ∀ i, i < n → P i = true ∨ Q i = true)
    (disjoint : ∀ i, i < n → ¬ (P i = true ∧ Q i = true))
    (noReverse : ∀ i, i + 1 < n → ¬ Arc (fun j => Q j = true) (fun j => P j = true) i) :
    ∀ j, j < n → (P j = true ↔ j < k) ∧ (Q j = true ↔ k ≤ j) := by
  have qUp (i j : Nat) (hij : i ≤ j) (hjn : j < n) (hit : Q i = true) : Q j = true := by
    have cov : ∀ x, i ≤ x → x ≤ j → Q x = true ∨ P x = true := by
      intro x _ hxj
      exact (cover x (by omega)).symm
    have noArc : ∀ x, i ≤ x → x < j →
        ¬ Arc (fun y => Q y = true) (fun y => P y = true) x := by
      intro x _ hxj
      exact noReverse x (by omega)
    exact stays_in_first hit cov noArc j hij (Nat.le_refl j)
  have pDown (i j : Nat) (hij : i ≤ j) (hjn : j < n) (hit : P j = true) : P i = true := by
    rcases cover i (by omega) with hP | hQ
    · exact hP
    · exact False.elim (disjoint j hjn ⟨hit, qUp i j hij hjn hQ⟩)
  have upper (j : Nat) (hjn : j < n) (hit : P j = true) : j < k := by
    have imp : ∀ i, i < n → decide (i < j+1) = true → P i = true := by
      intro i _ h
      have hij : i < j+1 := by simpa using h
      exact pDown i j (by omega) hjn hit
    have h := tally_mono imp
    rw [tally_prefix, Nat.min_eq_right (by omega), pCount] at h
    omega
  have lower (j : Nat) (hjn : j < n) (hit : Q j = true) : k ≤ j := by
    have imp : ∀ i, i < n → P i = true → decide (i < j) = true := by
      intro i hin hP
      by_cases hij : i < j
      · simp [hij]
      · exact False.elim (disjoint i hin ⟨hP, qUp j i (by omega) hin hit⟩)
    have h := tally_mono imp
    rw [pCount, tally_prefix, Nat.min_eq_right (by omega)] at h
    exact h
  intro j hj
  constructor
  · refine ⟨upper j hj, ?_⟩
    intro hjk
    rcases cover j hj with hP | hQ
    · exact hP
    · have hk := lower j hj hQ
      omega
  · refine ⟨lower j hj, ?_⟩
    intro hkj
    rcases cover j hj with hP | hQ
    · have hk := upper j hj hP
      omega
    · exact hQ

end TightBudget.ReflectedLine


namespace TightBudget.ReflectedLine

theorem tally_disjoint_or {P Q : Nat → Bool} {n : Nat}
    (disjoint : ∀ i, i < n → ¬ (P i = true ∧ Q i = true)) :
    tally (fun i => P i || Q i) n = tally P n + tally Q n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have prev := ih (fun i hi => disjoint i (by omega))
    cases hp : P n <;> cases hq : Q n <;> simp [tally, hp, hq] <;> try omega
    exact False.elim (disjoint n (by omega) ⟨hp,hq⟩)

theorem tally_list_member (xs : List Nat) (n : Nat) :
    xs.Nodup → (∀ i, i ∈ xs → i < n) →
      tally (fun i => decide (i ∈ xs)) n = xs.length := by
  induction xs with
  | nil =>
    intro _ _
    have empty : ∀ m : Nat, tally (fun _ => false) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [tally, ih]
    simpa using empty n
  | cons x xs ih =>
    intro nd bound
    obtain ⟨nn, ndTail⟩ := List.nodup_cons.mp nd
    have hx : x < n := bound x (by simp)
    have tailBound : ∀ i, i ∈ xs → i < n := by
      intro i hi
      exact bound i (by simp [hi])
    let singleton : Nat → Bool := fun i => decide (i = x)
    let tail : Nat → Bool := fun i => decide (i ∈ xs)
    have unionEq : ∀ i, i < n → decide (i ∈ x :: xs) = (singleton i || tail i) := by
      intro i _
      simp [singleton, tail]
    have disjoint : ∀ i, i < n → ¬ (singleton i = true ∧ tail i = true) := by
      intro i _ hit
      have equ : i = x := by simpa [singleton] using hit.1
      have mem : i ∈ xs := by simpa [tail] using hit.2
      exact nn (equ ▸ mem)
    rw [tally_congr unionEq, tally_disjoint_or disjoint]
    simp [singleton, tail, tally_single, hx, ih ndTail tailBound, Nat.add_comm]

theorem reflected_list_nodup {b : Nat} {xs : List Nat}
    (nd : xs.Nodup) (bound : ∀ i, i ∈ xs → i ≤ b) :
    (xs.map (fun i => b - i)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nn, ndTail⟩ := List.nodup_cons.mp nd
    have hx : x ≤ b := bound x (by simp)
    have tailBound : ∀ i, i ∈ xs → i ≤ b := by
      intro i hi
      exact bound i (by simp [hi])
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ndTail tailBound⟩
    intro mem
    obtain ⟨i, hi, equal⟩ := List.mem_map.mp mem
    have hib := tailBound i hi
    have hix : i = x := by omega
    exact nn (hix ▸ hi)

theorem tally_reflected_list {b : Nat} {xs : List Nat}
    (nd : xs.Nodup) (bound : ∀ i, i ∈ xs → i ≤ b) :
    tally (fun i => decide (b - i ∈ xs)) (b + 1) = xs.length := by
  let rev : List Nat := xs.map (fun i => b - i)
  have equal : ∀ i, i < b+1 → decide (b-i ∈ xs) = decide (i ∈ rev) := by
    intro i hib
    have iffMem : b-i ∈ xs ↔ i ∈ rev := by
      constructor
      · intro hit
        exact List.mem_map.mpr ⟨b-i, hit, by omega⟩
      · intro hit
        obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
        have hjb := bound j hj
        have h : j = b - i := by omega
        exact h ▸ hj
    simp [iffMem]
  rw [tally_congr equal]
  have boundRev : ∀ i, i ∈ rev → i < b+1 := by
    intro i hit
    obtain ⟨j, _, eq⟩ := List.mem_map.mp hit
    omega
  rw [tally_list_member rev (b+1) (reflected_list_nodup nd bound) boundRev]
  simp [rev]

/-- List form of the long-row high-edge lemma, isolating its numeric hypotheses.
    The positive-weight and endpoint-budget tests appear as structural exclusions. -/
theorem disjoint_list_top_edges
    {xs ys : List Nat} {k b : Nat}
    (hk : 2 ≤ k) (size : b + 2 = 2*k)
    (xCount : xs.length = k) (yCount : ys.length = k)
    (xDistinct : xs.Nodup) (yDistinct : ys.Nodup)
    (xBound : ∀ i, i ∈ xs → i ≤ b) (yBound : ∀ i, i ∈ ys → i ≤ b)
    (xZero : 0 ∈ xs) (yZero : 0 ∈ ys)
    (hasNext : ∃ x y, x ∈ xs ∧ y ∈ ys ∧ x+y = b-1)
    (notInitial : ¬ ∀ i, i < k → i ∈ xs ∧ i ∈ ys)
    (xNotEndpoint : ¬ (b-1 ∈ xs ∧ b ∈ xs))
    (yNotEndpoint : ¬ (b-1 ∈ ys ∧ b ∈ ys)) :
    ∃ x y x' y', x ∈ xs ∧ y ∈ ys ∧ x' ∈ xs ∧ y' ∈ ys ∧
      x+y = b ∧ x'+y' = b-1 ∧ x ≠ x' ∧ y ≠ y' := by
  let P : Nat → Bool := fun i => decide (i ∈ xs)
  let Q : Nat → Bool := fun i => decide (b-i ∈ ys)
  have countP : tally P (b+1) = k := by
    rw [tally_list_member xs (b+1) xDistinct (fun i hi => by have := xBound i hi; omega), xCount]
  have countQ : tally Q (b+1) = k := by
    rw [tally_reflected_list yDistinct yBound, yCount]
  have pLeft : P 0 = true := by simpa [P] using xZero
  have qRight : Q b = true := by simpa [Q] using yZero
  have hasArc : ∃ i, i < b ∧ P i = true ∧ Q (i+1) = true := by
    obtain ⟨x,y,hx,hy,eq⟩ := hasNext
    have hib : x < b := by omega
    have h : b-(x+1)=y := by omega
    exact ⟨x, hib, by simpa [P] using hx, by simpa [Q,h] using hy⟩
  have notMidpoint :
      ¬ ∀ j, j ≤ b → (P j = true ↔ j < k) ∧ (Q j = true ↔ k-1 ≤ j) := by
    intro mid
    apply notInitial
    intro j hj
    have hjb : j ≤ b := by omega
    have h1 := (mid j hjb).1.mpr hj
    have h2 := (mid (b-j) (by omega)).2.mpr (by omega)
    have hback : b-(b-j) = j := by omega
    exact ⟨by simpa [P] using h1, by simpa [Q,hback] using h2⟩
  have notRightPair : ¬ (P (b-1) = true ∧ P b = true) := by
    simpa [P] using xNotEndpoint
  have notLeftPair : ¬ (Q 0 = true ∧ Q 1 = true) := by
    intro h
    apply yNotEndpoint
    exact ⟨by simpa [Q] using h.2, by simpa [Q] using h.1⟩
  obtain ⟨z,i,zP,zQ,hib,iP,nextQ,differentP,differentQ⟩ :=
    exists_disjoint_pair size countP countQ pLeft qRight hasArc
      notMidpoint notRightPair notLeftPair
  have hz : z ∈ xs := by simpa [P] using zP
  have hzb := xBound z hz
  exact ⟨z,b-z,i,b-(i+1),hz,by simpa [Q] using zQ,by simpa [P] using iP,
    by simpa [Q] using nextQ,by omega,by omega,differentP,by omega⟩

end TightBudget.ReflectedLine



namespace TightBudget.ReflectedLine

/-- List form of the short-row lemma: failure of both high sums forces both
    columns to contain the whole initial interval. -/
theorem list_high_sum_or_initial
    {xs ys : List Nat} {k : Nat}
    (hk : 0 < k)
    (xCount : xs.length = k) (yCount : ys.length = k)
    (xDistinct : xs.Nodup) (yDistinct : ys.Nodup)
    (xBound : ∀ i, i ∈ xs → i ≤ 2*k-1) (yBound : ∀ i, i ∈ ys → i ≤ 2*k-1) :
    (∃ x y, x ∈ xs ∧ y ∈ ys ∧ (x+y = 2*k-1 ∨ x+y = 2*k)) ∨
      (∀ i, i < k → i ∈ xs ∧ i ∈ ys) := by
  classical
  by_cases good : ∃ x y, x ∈ xs ∧ y ∈ ys ∧ (x+y = 2*k-1 ∨ x+y = 2*k)
  · exact Or.inl good
  let b := 2*k-1
  have size : b+1 = 2*k := by dsimp [b]; omega
  let P : Nat → Bool := fun i => decide (i ∈ xs)
  let Q : Nat → Bool := fun i => decide (b-i ∈ ys)
  let common : Nat → Bool := fun i => P i && Q i
  let gap : Nat → Bool := fun i => !(P i || Q i)
  have countP : tally P (b+1) = k := by
    rw [tally_list_member xs (b+1) xDistinct (fun i hi => by have := xBound i hi; omega), xCount]
  have countQ : tally Q (b+1) = k := by
    rw [tally_reflected_list yDistinct yBound, yCount]
  have disjoint : ∀ i, i < b+1 → ¬ (P i = true ∧ Q i = true) := by
    intro i hib hit
    exact good ⟨i,b-i,by simpa [P] using hit.1,by simpa [Q] using hit.2,
      Or.inl (by dsimp [b] at *; omega)⟩
  have noCommon : tally common (b+1) = 0 := by
    by_cases h : tally common (b+1) = 0
    · exact h
    · have positive : 0 < tally common (b+1) := by omega
      obtain ⟨i, hib, hi⟩ := (tally_pos_iff common (b+1)).mp positive
      exact False.elim (disjoint i hib (by simpa [common] using hi))
  have noGap : tally gap (b+1) = 0 := by
    have h := tally_partition P Q (b+1)
    change tally P (b+1)+tally Q (b+1)+tally gap (b+1) =
      (b+1)+tally common (b+1) at h
    rw [countP,countQ,noCommon] at h
    omega
  have cover : ∀ i, i < b+1 → P i = true ∨ Q i = true := by
    intro i hib
    by_cases hi : P i = true
    · exact Or.inl hi
    · by_cases hj : Q i = true
      · exact Or.inr hj
      · have hit : gap i = true := by simp [gap,hi,hj]
        have pos := (tally_pos_iff gap (b+1)).mpr ⟨i,hib,hit⟩
        omega
  have noReverse : ∀ i, i+1 < b+1 →
      ¬ Arc (fun j => Q j = true) (fun j => P j = true) i := by
    intro i hib hit
    exact good ⟨i+1,b-i,by simpa [P] using hit.2,by simpa [Q] using hit.1,
      Or.inr (by omega)⟩
  have shape := complementary_split countP cover disjoint noReverse
  right
  intro i hik
  have pMem := (shape i (by omega)).1.mpr hik
  have qMem := (shape (b-i) (by omega)).2.mpr (by omega)
  have back : b-(b-i)=i := by omega
  exact ⟨by simpa [P] using pMem,by simpa [Q,back] using qMem⟩

end TightBudget.ReflectedLine



namespace TightBudget.ReflectedLine

/-- A length-k list containing the entire initial interval is its permutation. -/
theorem perm_initial_of_contains {xs : List Nat} {k : Nat}
    (len : xs.length = k) (nd : xs.Nodup)
    (contains : ∀ i, i < k → i ∈ xs) : xs.Perm (List.range k) := by
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).2
  intro i
  constructor
  · intro mem
    by_cases inside : i < k
    · exact List.mem_range.mpr inside
    · have notInRange : i ∉ List.range k := fun hit => inside (List.mem_range.mp hit)
      have ndExtended : (i :: List.range k).Nodup := List.nodup_cons.mpr ⟨notInRange,List.nodup_range⟩
      have subsetExtended : i :: List.range k ⊆ xs := by
        intro j h
        rcases List.mem_cons.mp h with eq | inRange
        · exact eq.symm ▸ mem
        · exact contains j (List.mem_range.mp inRange)
      have h := ndExtended.length_le_of_subset subsetExtended
      simp [len] at h
      omega
  · intro h
    exact contains i (List.mem_range.mp h)

end TightBudget.ReflectedLine


