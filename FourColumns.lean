import DeletionInduction
import ReflectedLine

/-! The finite-list form of the four-column theorem. -/

namespace TightBudget

private theorem interval_prev {k : Nat} (hk : 0 < k) :
    intervalSum k = intervalSum (k-1) + (k-1) := by
  have eq : k-1+1=k := by omega
  exact eq ▸ intervalSum_succ (k-1)

private theorem interval_prev_two {k : Nat} (hk : 2 ≤ k) :
    intervalSum k = intervalSum (k-2) + (k-2) + (k-1) := by
  rw [interval_prev (by omega : 0 < k), interval_prev (by omega : 0 < k-1)]
  rw [show k-1-1=k-2 by omega]

private theorem sum_initial {xs : List Nat} {k : Nat}
    (nd : xs.Nodup) (len : xs.length = k)
    (all : ∀ i, i < k → i ∈ xs) : xs.sum = intervalSum k := by
  have sub : xs ⊆ List.range k := by
    intro x hx
    rw [List.mem_range]
    by_cases hit : x < k
    · exact hit
    · have xn : x ∉ List.range k := by simpa [List.mem_range] using hit
      have contain : x :: List.range k ⊆ xs := by
        intro y hy
        rcases List.mem_cons.mp hy with eq | yr
        · exact eq ▸ hx
        · exact all y (List.mem_range.mp yr)
      have h := (List.nodup_cons.mpr ⟨xn,List.nodup_range⟩).length_le_of_subset contain
      simp [len] at h
      omega
  have p : xs.Perm (List.range k) := (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
    (fun x => ⟨fun hx => sub hx, fun hx => all x (List.mem_range.mp hx)⟩)
  exact p.sum_nat

private theorem short_with_excess {xs ys : List Nat} {k : Nat}
    (hk : 0 < k)
    (lx : xs.length = k) (ly : ys.length = k)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (pos : 2 * intervalSum k < xs.sum + ys.sum)
    (cap : xs.sum + ys.sum ≤ 2 * intervalSum k + k) :
    ∃ x y, x ∈ xs ∧ y ∈ ys ∧ (x+y = 2*k-1 ∨ x+y = 2*k) := by
  have tx := sum_minimum nx
  have ty := sum_minimum ny
  rw [lx] at tx
  rw [ly] at ty
  have step := interval_prev hk
  have xb : ∀ x, x ∈ xs → x ≤ 2*k-1 := by
    intro x hx
    have h := sum_bound_element nx hx
    rw [lx] at h
    omega
  have yb : ∀ y, y ∈ ys → y ≤ 2*k-1 := by
    intro y hy
    have h := sum_bound_element ny hy
    rw [ly] at h
    omega
  rcases ReflectedLine.list_high_sum_or_initial hk lx ly nx ny xb yb with top | init
  · exact top
  · have hxs := sum_initial nx lx (fun i hi => (init i hi).1)
    have hys := sum_initial ny ly (fun i hi => (init i hi).2)
    omega

private theorem long_with_excess {xs ys : List Nat} {k : Nat}
    (hk : 2 ≤ k)
    (lx : xs.length = k) (ly : ys.length = k)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (pos : 2 * intervalSum k < xs.sum + ys.sum)
    (cap : xs.sum + ys.sum < 2 * intervalSum k + k) :
    ∃ x y x' y', x ∈ xs ∧ y ∈ ys ∧ x' ∈ xs ∧ y' ∈ ys ∧
      x+y = 2*k-2 ∧ x'+y' = 2*k-3 ∧ x ≠ x' ∧ y ≠ y' := by
  let b := 2*k-2
  have tx := sum_minimum nx
  have ty := sum_minimum ny
  rw [lx] at tx
  rw [ly] at ty
  have step := interval_prev (by omega : 0 < k)
  have step₂ := interval_prev_two hk
  have xb : ∀ x, x ∈ xs → x ≤ b := by
    intro x hx
    have h := sum_bound_element nx hx
    rw [lx] at h
    dsimp [b]
    omega
  have yb : ∀ y, y ∈ ys → y ≤ b := by
    intro y hy
    have h := sum_bound_element ny hy
    rw [ly] at h
    dsimp [b]
    omega
  have xzero : 0 ∈ xs := by
    by_cases hit : 0 ∈ xs
    · exact hit
    · have h := sum_lower nx 1 (fun x hx => by
        have hne : x ≠ 0 := fun eq => hit (eq ▸ hx)
        omega)
      rw [lx, Nat.one_mul] at h
      omega
  have yzero : 0 ∈ ys := by
    by_cases hit : 0 ∈ ys
    · exact hit
    · have h := sum_lower ny 1 (fun y hy => by
        have hne : y ≠ 0 := fun eq => hit (eq ▸ hy)
        omega)
      rw [ly, Nat.one_mul] at h
      omega
  have xnot : ¬ (b-1 ∈ xs ∧ b ∈ xs) := by
    rintro ⟨h, g⟩
    have hh := sum_bound_two_elements nx h g (by dsimp [b]; omega)
    rw [lx] at hh
    dsimp [b] at hh
    omega
  have ynot : ¬ (b-1 ∈ ys ∧ b ∈ ys) := by
    rintro ⟨h, g⟩
    have hh := sum_bound_two_elements ny h g (by dsimp [b]; omega)
    rw [ly] at hh
    dsimp [b] at hh
    omega
  have notBoth : ¬ (b ∈ xs ∧ b ∈ ys) := by
    rintro ⟨hx,hy⟩
    have h := sum_bound_element nx hx
    have j := sum_bound_element ny hy
    rw [lx] at h
    rw [ly] at j
    dsimp [b] at h j
    omega
  have ex : ∀ x ∈ xs.erase b, x ≤ b-1 := by
    intro x hx
    obtain ⟨ne, old⟩ := (List.Nodup.mem_erase_iff nx).mp hx
    have limit := xb x old
    omega
  have ey : ∀ y ∈ ys.erase b, y ≤ b-1 := by
    intro y hy
    obtain ⟨ne, old⟩ := (List.Nodup.mem_erase_iff ny).mp hy
    have limit := yb y old
    omega
  have many : b-1+1 < (xs.erase b).length + (ys.erase b).length := by
    by_cases hx : b ∈ xs
    · have hy : b ∉ ys := fun hit => notBoth ⟨hx,hit⟩
      rw [List.length_erase_of_mem hx, List.erase_of_not_mem hy, lx, ly]
      dsimp [b]
      omega
    · rw [List.erase_of_not_mem hx]
      by_cases hy : b ∈ ys
      · rw [List.length_erase_of_mem hy, lx, ly]
        dsimp [b]
        omega
      · rw [List.erase_of_not_mem hy, lx, ly]
        dsimp [b]
        omega
  obtain ⟨x,hx,y,hy,eq⟩ := member_sum_of_length (nx.erase b) (ny.erase b) ex ey many
  have next : ∃ x y, x ∈ xs ∧ y ∈ ys ∧ x+y = b-1 :=
    ⟨x,y,List.mem_of_mem_erase hx,List.mem_of_mem_erase hy,eq⟩
  have different : ¬ ∀ i, i < k → i ∈ xs ∧ i ∈ ys := by
    intro both
    have hxs := sum_initial nx lx (fun i hi => (both i hi).1)
    have hys := sum_initial ny ly (fun i hi => (both i hi).2)
    omega
  obtain ⟨a,s,a',s',am,sm,am',sm',eqA,eqB,diffA,diffB⟩ :=
    ReflectedLine.disjoint_list_top_edges hk (show b+2=2*k by dsimp [b]; omega)
      lx ly nx ny xb yb xzero yzero next different xnot ynot
  refine ⟨a,s,a',s',am,sm,am',sm',eqA,?_,diffA,diffB⟩
  dsimp [b] at eqB
  omega

private theorem adjacent_total (p : Nat) :
    intervalSum (p+(p+1)) = 2*intervalSum p + 2*intervalSum (p+1) + p := by
  rw [intervalSum_add, Nat.mul_succ, intervalSum_square, intervalSum_succ]
  omega

private theorem lengths_after_left (c : Columns) (e : TopEdge c) (h : e.side = .left) :
    (c.delete e).a.length = c.a.length - 1 ∧ (c.delete e).b.length = c.b.length := by
  rcases e with ⟨side,edge,present,highest⟩
  change side = .left at h
  subst side
  change edge.1 ∈ c.a ∧ edge.2 ∈ c.u at present
  simp [Columns.delete, List.length_erase_of_mem present.1]

private theorem lengths_after_right (c : Columns) (e : TopEdge c) (h : e.side = .right) :
    (c.delete e).a.length = c.a.length ∧ (c.delete e).b.length = c.b.length - 1 := by
  rcases e with ⟨side,edge,present,highest⟩
  change side = .right at h
  subst side
  change edge.1 ∈ c.b ∧ edge.2 ∈ c.v at present
  simp [Columns.delete, List.length_erase_of_mem present.1]

private theorem same_size_safe (c : Columns) (e : TopEdge c)
    (pos : 0 < c.size) (same : c.a.length = c.b.length) : (c.delete e).allowed := by
  have hp : 0 < c.a.length := by dsimp [Columns.size] at pos; omega
  right
  left
  cases hs : e.side with
  | left =>
    obtain ⟨left,right⟩ := lengths_after_left c e hs
    omega
  | right =>
    obtain ⟨left,right⟩ := lengths_after_right c e hs
    omega

private theorem admissible_right_long (c : Columns) (hvalid : c.valid)
    (ha : c.allowed) (hp : 0 < c.size) (ordered : c.a.length ≤ c.b.length) :
    ∃ e : TopEdge c, (c.delete e).allowed := by
  by_cases equal : c.a.length = c.b.length
  · rcases ha with zero | unequal | hasTop
    · omega
    · exact (unequal equal).elim
    · obtain ⟨top⟩ := hasTop
      exact ⟨top,same_size_safe c top hp equal⟩
  have longer : c.a.length < c.b.length := by omega
  obtain ⟨longTop,hSide⟩ := longer_right_has_top c hvalid longer
  obtain ⟨newa,newb⟩ := lengths_after_right c longTop hSide
  by_cases gap : c.a.length + 1 < c.b.length
  · exact ⟨longTop,Or.inr (Or.inl (by omega))⟩
  have adjacent : c.b.length = c.a.length + 1 := by omega
  by_cases empty : c.a.length = 0
  · have cn : c.size = 1 := by dsimp [Columns.size]; omega
    have sz := delete_size c longTop
    exact ⟨longTop,Or.inl (by omega)⟩
  rcases hvalid with ⟨an,un,bn,vn,au,bv,tot⟩
  let p := c.a.length
  let q := c.b.length
  have hp0 : 0 < p := by dsimp [p]; omega
  have hq : q = p+1 := adjacent
  have ps : c.size = p+q := rfl
  have eq : c.a.sum+c.u.sum+c.b.sum+c.v.sum =
      2*intervalSum p + 2*intervalSum q + p := by
    change c.a.sum+c.u.sum+c.b.sum+c.v.sum = intervalSum (p+q) at tot
    have tick := adjacent_total p
    rw [← hq] at tick
    exact tot.trans tick
  have amin : intervalSum p ≤ c.a.sum := sum_minimum an
  have umin : intervalSum p ≤ c.u.sum := by simpa [p,au] using sum_minimum un
  have bmin : intervalSum q ≤ c.b.sum := sum_minimum bn
  have vmin : intervalSum q ≤ c.v.sum := by simpa [q,bv] using sum_minimum vn
  by_cases shortPositive : 2*intervalSum p < c.a.sum+c.u.sum
  · obtain ⟨x,s,hx,hs,second | first⟩ :=
      short_with_excess hp0 rfl au.symm an un shortPositive (by omega)
    · refine ⟨longTop,Or.inr (Or.inr ⟨⟨.left,(x,s),?_,?_⟩⟩)⟩
      · simpa [Columns.delete, hSide, Columns.present] using And.intro hx hs
      · change x+s+1 = (c.delete longTop).size
        have size := delete_size c longTop
        omega
    · let e : TopEdge c := ⟨.left,(x,s),⟨hx,hs⟩,by
        change x+s+1 = c.size
        omega⟩
      obtain ⟨la,lb⟩ := lengths_after_left c e rfl
      exact ⟨e,Or.inr (Or.inl (by omega))⟩
  · obtain ⟨x,s,x',s',hx,hs,hx',hs',first,second,dx,ds⟩ :=
      long_with_excess (show 2 ≤ q by omega) rfl bv.symm bn vn (by omega) (by omega)
    let e : TopEdge c := ⟨.right,(x,s),⟨hx,hs⟩,by
        change x+s+1 = c.size
        omega⟩
    refine ⟨e,Or.inr (Or.inr ⟨⟨.right,(x',s'),?_,?_⟩⟩)⟩
    · exact ⟨(List.mem_erase_of_ne dx.symm).mpr hx', (List.mem_erase_of_ne ds.symm).mpr hs'⟩
    · change x'+s'+1 = (c.delete e).size
      have size := delete_size c e
      omega

def Columns.flip (c : Columns) : Columns := ⟨c.b,c.v,c.a,c.u⟩

theorem flip_valid (c : Columns) (h : c.valid) : c.flip.valid := by
  rcases h with ⟨ha,hu,hb,hv,au,bv,tot⟩
  refine ⟨hb,hv,ha,hu,bv,au,?_⟩
  have size : c.flip.size = c.size := by simp [Columns.flip,Columns.size,Nat.add_comm]
  rw [size]
  simp only [Columns.total,Columns.flip] at tot ⊢
  omega

def TopEdge.flip {c : Columns} (e : TopEdge c) : TopEdge c.flip :=
  ⟨(match e.side with | .left => .right | .right => .left),e.edge,by
      rcases e with ⟨side,edge,present,highest⟩
      cases side <;> exact present,
    by simpa [Columns.flip,Columns.size,Nat.add_comm] using e.highest⟩

theorem flip_allowed (c : Columns) (h : c.allowed) : c.flip.allowed := by
  rcases h with empty | notEqual | hasTop
  · exact Or.inl (by simpa [Columns.flip,Columns.size,Nat.add_comm] using empty)
  · exact Or.inr (Or.inl (by simpa [Columns.flip,ne_comm] using notEqual))
  · obtain ⟨edge⟩ := hasTop
    exact Or.inr (Or.inr ⟨edge.flip⟩)

theorem safe_choice_four_columns : SafeChoice := by
  intro c valid allowed positive
  by_cases ordered : c.a.length ≤ c.b.length
  · obtain ⟨e,safe⟩ := admissible_right_long c valid allowed positive ordered
    exact ⟨e,Or.inl safe⟩
  · obtain ⟨e,safe⟩ := admissible_right_long c.flip (flip_valid c valid)
      (flip_allowed c allowed) (by simpa [Columns.flip,Columns.size,Nat.add_comm] using positive)
      (by simp [Columns.flip]; omega)
    have identity : c.delete e.flip = (c.flip.delete e).flip := by
      rcases e with ⟨side,edge,found,highest⟩
      cases side <;> rfl
    exact ⟨e.flip,Or.inl (identity ▸ flip_allowed _ safe)⟩

theorem four_columns (c : Columns) (valid : c.valid) (allowed : c.allowed) : c.solved :=
  solve_from_safe_choice safe_choice_four_columns c valid allowed


theorem solved_implies_allowed (c : Columns) (solved : c.solved) : c.allowed := by
  by_cases he : c.size = 0
  · exact Or.inl he
  rcases solved with ⟨wa,wb,ha,hu,hb,hv,outputs⟩
  have inRange : c.size - 1 ∈ List.range c.size := List.mem_range.mpr (by omega)
  have inOutputs := outputs.mem_iff.mpr inRange
  obtain ⟨e,found,highest⟩ := List.mem_map.mp inOutputs
  have ht : edgeSum e + 1 = c.size := by omega
  right
  right
  rcases List.mem_append.mp found with left | right
  · have ex := ha.mem_iff.mp (List.mem_map.mpr ⟨e,left,rfl⟩)
    have ey := hu.mem_iff.mp (List.mem_map.mpr ⟨e,left,rfl⟩)
    exact ⟨⟨.left,e,⟨ex,ey⟩,ht⟩⟩
  · have ex := hb.mem_iff.mp (List.mem_map.mpr ⟨e,right,rfl⟩)
    have ey := hv.mem_iff.mp (List.mem_map.mpr ⟨e,right,rfl⟩)
    exact ⟨⟨.right,e,⟨ex,ey⟩,ht⟩⟩

theorem four_columns_iff (c : Columns) (valid : c.valid) : c.solved ↔ c.allowed :=
  ⟨solved_implies_allowed c, four_columns c valid⟩

def originalColumns (a b : List Nat) : Columns :=
  ⟨a,List.range a.length,b,List.range b.length⟩

private theorem sum_interval_of_bound {xs : List Nat} {k : Nat} (nd : xs.Nodup)
    (len : xs.length = k) (bound : ∀ x ∈ xs, x < k) : xs.sum = intervalSum k := by
  apply sum_initial nd len
  intro x hx
  by_cases hit : x ∈ xs
  · exact hit
  · have incl : x :: xs ⊆ List.range k := by
      intro y hy
      rw [List.mem_range]
      rcases List.mem_cons.mp hy with eq | old
      · exact eq ▸ hx
      · exact bound y old
    have many := (List.nodup_cons.mpr ⟨hit,nd⟩).length_le_of_subset incl
    simp [len] at many
    omega

private theorem large_value_gets_slot {a b : List Nat} {k x : Nat}
    (la : a.length = k) (lb : b.length = k) (ndA : a.Nodup) (ndB : b.Nodup)
    (budget : a.sum+b.sum=k*k) (hx : x ∈ a) (large : k ≤ x) :
    ∃ s ∈ List.range k, x+s+1=k+k := by
  have bk : 0 < k := by
    have positive : 0 < a.length := List.length_pos_of_mem hx
    omega
  have mina := sum_bound_element ndA hx
  have minb := sum_minimum ndB
  rw [la] at mina
  rw [lb] at minb
  have prev := interval_prev bk
  have sq := intervalSum_square k
  have cap : x ≤ 2*k-1 := by omega
  refine ⟨2*k-1-x,List.mem_range.mpr (by omega),by omega⟩

/-- The original statement, with the two bijections represented by
    lists of pairs whose projections are the required permutations. -/
theorem original (a b : List Nat) (ndA : a.Nodup) (ndB : b.Nodup)
    (budget : a.sum+b.sum=a.length*b.length) : (originalColumns a b).solved := by
  let p := a.length
  let q := b.length
  have valid : (originalColumns a b).valid := by
    refine ⟨ndA,List.nodup_range,ndB,List.nodup_range,by simp [originalColumns],
      by simp [originalColumns],?_⟩
    change a.sum + intervalSum p + b.sum + intervalSum q = intervalSum (p+q)
    rw [intervalSum_add]
    change a.sum+b.sum=p*q at budget
    omega
  apply four_columns _ valid
  by_cases equal : p = q
  · by_cases empty : p = 0
    · exact Or.inl (by change p+q=0; omega)
    have positive : 0 < p := by omega
    have bLength : b.length = p := equal.symm
    have sqBudget : a.sum+b.sum=p*p := by
      change a.sum+b.sum=p*q at budget
      simpa [← equal] using budget
    have anyLarge : (∃ x ∈ a, p ≤ x) ∨ (∃ x ∈ b, p ≤ x) := by
      by_cases hasA : ∃ x ∈ a, p ≤ x
      · exact Or.inl hasA
      · by_cases hasB : ∃ x ∈ b, p ≤ x
        · exact Or.inr hasB
        · have sa := sum_interval_of_bound ndA rfl (fun x hx => by
            exact Nat.lt_of_not_ge (fun hn => hasA ⟨x,hx,hn⟩))
          have sb := sum_interval_of_bound ndB bLength (fun x hx => by
            exact Nat.lt_of_not_ge (fun hn => hasB ⟨x,hx,hn⟩))
          change a.sum = intervalSum p at sa
          have sq := intervalSum_square p
          omega
    right
    right
    rcases anyLarge with ⟨x,hx,large⟩ | ⟨x,hx,large⟩
    · obtain ⟨s,hs,sum⟩ := large_value_gets_slot rfl bLength ndA ndB sqBudget hx large
      refine ⟨⟨.left,(x,s),⟨hx,hs⟩,?_⟩⟩
      change x+s+1=p+q
      omega
    · have swapped : b.sum+a.sum=p*p := by omega
      obtain ⟨s,hs,sum⟩ := large_value_gets_slot bLength rfl ndB ndA swapped hx large
      refine ⟨⟨.right,(x,s),⟨hx,?_⟩,?_⟩⟩
      · change s ∈ List.range q
        rwa [← equal]
      · change x+s+1=p+q
        omega
  · exact Or.inr (Or.inl equal)

end TightBudget

#print axioms TightBudget.four_columns_iff
#print axioms TightBudget.original

