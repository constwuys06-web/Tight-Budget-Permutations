import Std

/-!
Checks the budget-preserving deletion, restoration of the four column
permutations and the interval of outputs, and the outer induction.
The local existence of a safe one- or two-edge deletion is an explicit
hypothesis of the final theorem in this file.
-/

namespace TightBudget

structure Columns where
  a : List Nat
  u : List Nat
  b : List Nat
  v : List Nat

def Columns.size (c : Columns) : Nat := c.a.length + c.b.length

def Columns.total (c : Columns) : Nat := c.a.sum + c.u.sum + c.b.sum + c.v.sum

def Columns.valid (c : Columns) : Prop :=
  c.a.Nodup ∧ c.u.Nodup ∧ c.b.Nodup ∧ c.v.Nodup ∧
  c.a.length = c.u.length ∧ c.b.length = c.v.length ∧
  c.total = (List.range c.size).sum

abbrev Pair := Nat × Nat

def edgeSum (e : Pair) : Nat := e.1 + e.2

def Columns.solved (c : Columns) : Prop :=
  ∃ wa wb : List Pair,
    (wa.map Prod.fst).Perm c.a ∧ (wa.map Prod.snd).Perm c.u ∧
    (wb.map Prod.fst).Perm c.b ∧ (wb.map Prod.snd).Perm c.v ∧
    ((wa ++ wb).map edgeSum).Perm (List.range c.size)

inductive Side where
  | left
  | right

def Columns.present (c : Columns) (side : Side) (e : Pair) : Prop :=
  match side with
  | .left => e.1 ∈ c.a ∧ e.2 ∈ c.u
  | .right => e.1 ∈ c.b ∧ e.2 ∈ c.v

structure TopEdge (c : Columns) where
  side : Side
  edge : Pair
  present : c.present side edge
  highest : edgeSum edge + 1 = c.size

def Columns.delete (c : Columns) (e : TopEdge c) : Columns :=
  match e.side with
  | .left => ⟨c.a.erase e.edge.1, c.u.erase e.edge.2, c.b, c.v⟩
  | .right => ⟨c.a, c.u, c.b.erase e.edge.1, c.v.erase e.edge.2⟩

def Columns.allowed (c : Columns) : Prop :=
  c.size = 0 ∨ c.a.length ≠ c.b.length ∨ Nonempty (TopEdge c)

theorem delete_size (c : Columns) (e : TopEdge c) : (c.delete e).size + 1 = c.size := by
  rcases e with ⟨side, edge, he, hi⟩
  cases side with
  | left =>
    change edge.1 ∈ c.a ∧ edge.2 ∈ c.u at he
    have hl : 0 < c.a.length := List.length_pos_iff.mpr (fun hn => by simpa [hn] using he.1)
    simp only [Columns.delete, Columns.size, List.length_erase_of_mem he.1]
    omega
  | right =>
    change edge.1 ∈ c.b ∧ edge.2 ∈ c.v at he
    have hl : 0 < c.b.length := List.length_pos_iff.mpr (fun hn => by simpa [hn] using he.1)
    simp only [Columns.delete, Columns.size, List.length_erase_of_mem he.1]
    omega

private theorem sum_delete {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    xs.sum = x + (xs.erase x).sum := by
  simpa only [List.sum_cons] using (List.perm_cons_erase h).sum_nat

theorem delete_total (c : Columns) (e : TopEdge c) :
    (c.delete e).total + edgeSum e.edge = c.total := by
  rcases e with ⟨side, edge, he, hi⟩
  cases side with
  | left =>
    change edge.1 ∈ c.a ∧ edge.2 ∈ c.u at he
    simp only [Columns.delete, Columns.total, edgeSum]
    have hx := sum_delete he.1
    have hy := sum_delete he.2
    omega
  | right =>
    change edge.1 ∈ c.b ∧ edge.2 ∈ c.v at he
    simp only [Columns.delete, Columns.total, edgeSum]
    have hx := sum_delete he.1
    have hy := sum_delete he.2
    omega

private theorem interval_budget_after_delete (c : Columns) (e : TopEdge c)
    (ht : c.total = (List.range c.size).sum) :
    (c.delete e).total = (List.range (c.delete e).size).sum := by
  have hs := delete_size c e
  have he : edgeSum e.edge = (c.delete e).size := by
    have h := e.highest
    omega
  have hb := delete_total c e
  rw [← hs, List.range_succ, List.sum_append] at ht
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at ht
  omega

theorem delete_valid {c : Columns} (hv : c.valid) (e : TopEdge c) :
    (c.delete e).valid := by
  rcases hv with ⟨ha, hu, hb, hv, hau, hbv, ht⟩
  have budget := interval_budget_after_delete c e ht
  rcases e with ⟨side, edge, he, hi⟩
  cases side with
  | left =>
    change edge.1 ∈ c.a ∧ edge.2 ∈ c.u at he
    exact ⟨ha.erase _, hu.erase _, hb, hv,
      by simp only [Columns.delete, List.length_erase_of_mem he.1,
        List.length_erase_of_mem he.2, hau],
      hbv, budget⟩
  | right =>
    change edge.1 ∈ c.b ∧ edge.2 ∈ c.v at he
    exact ⟨ha, hu, hb.erase _, hv.erase _, hau,
      by simp only [Columns.delete, List.length_erase_of_mem he.1,
        List.length_erase_of_mem he.2, hbv],
      budget⟩

private theorem restore_range {n : Nat} {xs : List Nat}
    (h : xs.Perm (List.range n)) : (n :: xs).Perm (List.range (n + 1)) := by
  rw [List.range_succ]
  exact (h.cons n).trans (List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))

theorem restore {c : Columns} (e : TopEdge c)
    (h : (c.delete e).solved) : c.solved := by
  have size := delete_size c e
  have hsum : edgeSum e.edge = (c.delete e).size := by
    have high := e.highest
    omega
  rcases h with ⟨wa, wb, ha, hu, hb, hv, hy⟩
  have outputs := restore_range hy
  rw [size] at outputs
  rcases e with ⟨side, edge, present, highest⟩
  cases side with
  | left =>
    change edge.1 ∈ c.a ∧ edge.2 ∈ c.u at present
    refine ⟨edge :: wa, wb,
      (ha.cons edge.1).trans (List.perm_cons_erase present.1).symm,
      (hu.cons edge.2).trans (List.perm_cons_erase present.2).symm,
      hb, hv, ?_⟩
    simpa only [List.cons_append, List.map_cons, hsum, size] using outputs
  | right =>
    change edge.1 ∈ c.b ∧ edge.2 ∈ c.v at present
    refine ⟨wa, edge :: wb, ha, hu,
      (hb.cons edge.1).trans (List.perm_cons_erase present.1).symm,
      (hv.cons edge.2).trans (List.perm_cons_erase present.2).symm, ?_⟩
    rw [List.map_append, List.map_cons]
    refine List.perm_middle.trans ?_
    simpa only [List.map_append, hsum, size] using outputs

private theorem solved_zero {c : Columns} (h : c.valid) (hz : c.size = 0) :
    c.solved := by
  rcases h with ⟨_, _, _, _, hau, hbv, _⟩
  have ha : c.a.length = 0 := by simp only [Columns.size] at hz; omega
  have hb : c.b.length = 0 := by simp only [Columns.size] at hz; omega
  have hu : c.u.length = 0 := by omega
  have hv : c.v.length = 0 := by omega
  have hA := List.length_eq_zero_iff.mp ha
  have hB := List.length_eq_zero_iff.mp hb
  have hU := List.length_eq_zero_iff.mp hu
  have hV := List.length_eq_zero_iff.mp hv
  refine ⟨[], [], ?_⟩
  simp [hA, hB, hU, hV, hz]

def SafeChoice : Prop :=
  ∀ c : Columns, c.valid → c.allowed → 0 < c.size →
    ∃ e : TopEdge c,
      (c.delete e).allowed ∨
        ∃ f : TopEdge (c.delete e), ((c.delete e).delete f).allowed

theorem solve_from_safe_choice (choose : SafeChoice) (c : Columns)
    (h : c.valid) (hadm : c.allowed) : c.solved := by
  suffices ∀ n : Nat, ∀ c : Columns, c.size = n → c.valid → c.allowed → c.solved from
    this c.size c rfl h hadm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hsize hvalid hadm
    by_cases hn : n = 0
    · exact solved_zero hvalid (hsize.trans hn)
    have hp : 0 < c.size := by omega
    obtain ⟨edge, safe | ⟨next, safe⟩⟩ := choose c hvalid hadm hp
    · have hs := delete_size c edge
      exact restore edge (ih (c.delete edge).size (by omega) _
        rfl (delete_valid hvalid edge) safe)
    · have hs := delete_size c edge
      have ht := delete_size (c.delete edge) next
      exact restore edge (restore next (ih ((c.delete edge).delete next).size (by omega) _
        rfl (delete_valid (delete_valid hvalid edge) next) safe))


abbrev intervalSum (n : Nat) : Nat := (List.range n).sum

theorem intervalSum_succ (n : Nat) : intervalSum (n + 1) = intervalSum n + n := by
  unfold intervalSum
  rw [List.range_succ, List.sum_append]
  simp

theorem intervalSum_add (p q : Nat) :
    intervalSum (p + q) = intervalSum p + intervalSum q + p * q := by
  induction q with
  | zero => simp [intervalSum]
  | succ q ih =>
    rw [show p + q.succ = (p + q) + 1 by omega, intervalSum_succ, ih, intervalSum_succ,
      Nat.mul_succ]
    omega

theorem intervalSum_square (p : Nat) : p * p = 2 * intervalSum p + p := by
  induction p with
  | zero => simp [intervalSum]
  | succ p ih =>
    rw [Nat.succ_mul, Nat.mul_succ, intervalSum_succ]
    omega

theorem product_bound {p q : Nat} (h : p ≤ q) :
    p * q ≤ intervalSum p + intervalSum q + p := by
  let d := q - p
  have hq : q = p + d := by dsimp [d]; omega
  rw [hq, Nat.mul_add, intervalSum_square, intervalSum_add]
  omega

private theorem sorted_sum_lower (xs : List Nat) (lower : Nat)
    (hs : xs.Pairwise (· < ·))
    (hb : ∀ x ∈ xs, lower ≤ x) :
    lower * xs.length + intervalSum xs.length ≤ xs.sum := by
  induction xs generalizing lower with
  | nil => simp [intervalSum]
  | cons x xs ih =>
    have hx := hb x (List.mem_cons_self)
    have ht : ∀ y ∈ xs, lower + 1 ≤ y := by
      intro y hy
      have hxy := List.rel_of_pairwise_cons hs hy
      omega
    have hl := ih (lower + 1) hs.of_cons ht
    rw [List.length_cons, intervalSum_succ, List.sum_cons, Nat.mul_succ]
    rw [Nat.add_mul, Nat.one_mul] at hl
    omega

theorem sum_lower {xs : List Nat} (hnd : xs.Nodup) (lower : Nat)
    (hb : ∀ x ∈ xs, lower ≤ x) :
    lower * xs.length + intervalSum xs.length ≤ xs.sum := by
  let ys := xs.mergeSort (fun x y => decide (x ≤ y))
  have p : ys.Perm xs := List.mergeSort_perm _ _
  have nond : ys.Nodup := p.symm.nodup hnd
  have sortedLE : ys.Pairwise (fun x y => decide (x ≤ y) = true) :=
    List.pairwise_mergeSort
      (fun x y z hxy hyz => by simpa using Nat.le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))
      (fun x y => by rcases Nat.le_total x y with h | h <;> simp [h]) xs
  have sortedLT : ys.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at sortedLE ⊢
    intro i j hi hj hij
    have hle := of_decide_eq_true (sortedLE i j hi hj hij)
    by_cases hlt : ys[i] < ys[j]
    · exact hlt
    · have heq : ys[i] = ys[j] := by omega
      have hidx := nond.eq_of_getElem_eq hi hj heq
      omega
  have hb' : ∀ x ∈ ys, lower ≤ x := fun x hx => hb x (p.mem_iff.mp hx)
  have h := sorted_sum_lower ys lower sortedLT hb'
  rwa [p.length_eq, p.sum_nat] at h

theorem sum_minimum {xs : List Nat} (hnd : xs.Nodup) :
    intervalSum xs.length ≤ xs.sum := by
  simpa using sum_lower hnd 0 (fun x _ => Nat.zero_le x)

theorem sum_bound_element {xs : List Nat} (hnd : xs.Nodup) {x : Nat} (hx : x ∈ xs) :
    x + intervalSum (xs.length - 1) ≤ xs.sum := by
  have h := sum_minimum (hnd.erase x)
  have hs := sum_delete hx
  rw [List.length_erase_of_mem hx] at h
  omega

theorem sum_bound_two_elements {xs : List Nat} (hnd : xs.Nodup)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (hne : y ≠ x) :
    x + y + intervalSum (xs.length - 2) ≤ xs.sum := by
  have hy' : y ∈ xs.erase x := (List.mem_erase_of_ne hne).mpr hy
  have h := sum_bound_element (hnd.erase x) hy'
  have hs := sum_delete hx
  rw [List.length_erase_of_mem hx, show xs.length-1-1 = xs.length-2 by omega] at h
  omega

theorem member_sum_of_length {xs ys : List Nat} {target : Nat}
    (xd : xs.Nodup) (yd : ys.Nodup)
    (xb : ∀ x ∈ xs, x ≤ target) (yb : ∀ y ∈ ys, y ≤ target)
    (large : target + 1 < xs.length + ys.length) :
    ∃ x ∈ xs, ∃ y ∈ ys, x + y = target := by
  classical
  by_cases h : ∃ x ∈ xs, ∃ y ∈ ys, x + y = target
  · exact h
  · exfalso
    let reflected := ys.map (fun y => target - y)
    have ndReflected : reflected.Nodup := by
      apply List.pairwise_map.mpr
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij eq
      have hbi := yb ys[i] (List.getElem_mem hi)
      have hbj := yb ys[j] (List.getElem_mem hj)
      have heq : ys[i] = ys[j] := by omega
      have hind := yd.eq_of_getElem_eq hi hj heq
      omega
    have nd : (xs ++ reflected).Nodup := by
      refine List.nodup_append.mpr ⟨xd, ndReflected, ?_⟩
      intro x hx z hz eq
      subst z
      obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hz
      have yy := yb y hy
      exact h ⟨x, hx, y, hy, by omega⟩
    have contained : xs ++ reflected ⊆ List.range (target + 1) := by
      intro x hx
      rw [List.mem_range]
      rcases List.mem_append.mp hx with xsHit | refHit
      · have hxb := xb x xsHit
        omega
      · obtain ⟨y, _, eq⟩ := List.mem_map.mp refHit
        omega
    have count := nd.length_le_of_subset contained
    simp [reflected] at count
    omega

theorem longer_right_has_top (c : Columns) (hv : c.valid)
    (longer : c.a.length < c.b.length) :
    ∃ e : TopEdge c, e.side = .right := by
  rcases hv with ⟨ha, hu, hb, hv, hau, hbv, htotal⟩
  let p := c.a.length
  let q := c.b.length
  have xp : intervalSum p ≤ c.a.sum := sum_minimum ha
  have up : intervalSum p ≤ c.u.sum := by simpa [p, hau] using sum_minimum hu
  have bq : intervalSum q ≤ c.b.sum := sum_minimum hb
  have vq : intervalSum q ≤ c.v.sum := by simpa [q, hbv] using sum_minimum hv
  have positive : 0 < q := by dsimp [q]; omega
  have hPq : p ≤ q := by dsimp [p,q]; omega
  have product := product_bound hPq
  have tt : c.a.sum + c.u.sum + c.b.sum + c.v.sum =
      intervalSum p + intervalSum q + p * q := by
    dsimp [Columns.total, Columns.size] at htotal
    exact htotal.trans (intervalSum_add p q)
  have ts : intervalSum q = intervalSum (q - 1) + (q - 1) := by
    have hq : q - 1 + 1 = q := by omega
    exact hq ▸ intervalSum_succ (q - 1)
  have bx : ∀ x ∈ c.b, x ≤ c.size - 1 := by
    intro x hx
    have h := sum_bound_element hb hx
    change x + intervalSum (q - 1) ≤ c.b.sum at h
    change x ≤ p + q - 1
    omega
  have vx : ∀ x ∈ c.v, x ≤ c.size - 1 := by
    intro x hx
    have h := sum_bound_element hv hx
    rw [← hbv] at h
    change x + intervalSum (q - 1) ≤ c.v.sum at h
    change x ≤ p + q - 1
    omega
  have hlen : c.size - 1 + 1 < c.b.length + c.v.length := by
    dsimp [Columns.size]
    omega
  obtain ⟨x, hx, slot, hs, heq⟩ := member_sum_of_length hb hv bx vx hlen
  refine ⟨⟨.right, (x,slot), ⟨hx,hs⟩, ?_⟩, rfl⟩
  change x + slot + 1 = c.size
  dsimp [Columns.size] at heq ⊢
  omega

end TightBudget

