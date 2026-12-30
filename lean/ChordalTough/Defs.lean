module
public import Std

/-! Definitions, target statements, local exchange and counting step.
    Everything between the namespace opening and the end of `Counting` is copied verbatim
    from the reviewed file `work/lean/ChordalTough.lean`. -/
@[expose] public section
namespace ChordalTough

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

variable {n : Nat}

def Simple (G : Rel n) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def Noncomplete (G : Rel n) : Prop :=
  ∃ v w, v ≠ w ∧ ¬ G v w

def Consecutive {k : Nat} (i j : Fin k) : Prop :=
  (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

def Chordal (G : Rel n) : Prop :=
  ¬ ∃ (k : Nat) (_ : 4 ≤ k) (v : Fin k → Fin n),
    (∀ i j, v i = v j → i = j) ∧
    (∀ i j, G (v i) (v j) ↔ Consecutive i j)

def deleteEdge (G : Rel n) (x y : Fin n) : Rel n :=
  fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

/-- Connectivity on the surviving vertices after deleting X. -/
inductive Reach (G : Rel n) (X : List (Fin n)) : Fin n → Fin n → Prop where
  | refl {u} : u ∉ X → Reach G X u u
  | step {u v w} : Reach G X u v → G v w → w ∉ X → Reach G X u w

/-- The k representatives are in pairwise distinct surviving components. -/
def AtLeast (G : Rel n) (X : List (Fin n)) (k : Nat) : Prop :=
  ∃ r : Fin k → Fin n, (∀ i, r i ∉ X) ∧
    (∀ i j, i ≠ j → ¬ Reach G X (r i) (r j))

def Tough (G : Rel n) (p q : Nat) : Prop :=
  ∀ (X : List (Fin n)), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k →
    p * k ≤ q * X.length

def Attained (G : Rel n) (p q : Nat) : Prop :=
  ∃ (X : List (Fin n)), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧
    p * k = q * X.length

def MinimallyTough (G : Rel n) (p q : Nat) : Prop :=
  Noncomplete G ∧ Tough G p q ∧ Attained G p q ∧
    ∀ x y, G x y → ¬ Tough (deleteEdge G x y) p q

/-- Exact theorem to prove, with t represented by p/q. -/
def Target : Prop :=
  ∀ (n : Nat) (G : Rel n), Simple G → Chordal G →
    ∀ p q : Nat, 0 < q → q < p → ¬ MinimallyTough G p q

/-- A stronger sufficient statement which omits the attainment hypothesis. -/
def Removable : Prop :=
  ∀ (n : Nat) (G : Rel n), Simple G → Chordal G → Noncomplete G →
    ∀ p q : Nat, 0 < q → q < p → Tough G p q →
    ∃ x y, G x y ∧ Tough (deleteEdge G x y) p q

theorem target_of_removable (h : Removable) : Target := by
  intro n G hs hc p q hq hp hm
  obtain ⟨hn, ht, _, he⟩ := hm
  obtain ⟨x, y, hxy, keep⟩ := h n G hs hc hn p q hq hp ht
  exact he x y hxy keep

/-! The local exchange in Section 2 works without chordality. -/
namespace Local

variable {G H : Rel n} {X Y : List (Fin n)} {x y z w : Fin n} {p q k : Nat}

theorem trans (a : Reach G X x y) (b : Reach G X y z) : Reach G X x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem live (a : Reach G X x y) : x ∉ X ∧ y ∉ X := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem rev (hs : Simple G) (a : Reach G X x y) : Reach G X y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih =>
    exact trans (.step (.refl hw) (hs.2 _ _ he) (live b).2) ih

theorem mapPath (g : Fin n → Fin n) (hg : ∀ v, v ∉ Y → g v ∉ X)
    (he : ∀ u v, u ∉ Y → v ∉ Y → H u v → Reach G X (g u) (g v))
    (a : Reach H Y x y) : Reach G X (g x) (g y) := by
  induction a with
  | refl h => exact .refl (hg _ h)
  | step b adj hv ih => exact trans ih (he _ _ (live b).2 hv adj)

/-- Move representatives by f. Any new path pulls back by g to an old path. -/
theorem transfer (hs : Simple G) (ha : AtLeast G X k) (f g : Fin n → Fin n)
    (hf : ∀ v, v ∉ X → f v ∉ Y) (hg : ∀ v, v ∉ Y → g v ∉ X)
    (he : ∀ u v, u ∉ Y → v ∉ Y → H u v → Reach G X (g u) (g v))
    (back : ∀ u, u ∉ X → Reach G X u (g (f u))) : AtLeast H Y k := by
  obtain ⟨r, hr, hsep⟩ := ha
  refine ⟨fun i => f (r i), fun i => hf _ (hr i), ?_⟩
  intro i j hij a
  exact hsep i j hij (trans (back _ (hr i))
    (trans (mapPath g hg he a) (rev hs (back _ (hr j)))))

structure Witness (G : Rel n) (p q : Nat) (x y : Fin n)
    (X : List (Fin n)) (k : Nat) : Prop where
  nodup : X.Nodup
  many : 2 ≤ k
  parts : AtLeast (deleteEdge G x y) X k
  loss : q * X.length < p * k

theorem witness (h : ¬ Tough (deleteEdge G x y) p q) :
    ∃ X k, Witness G p q x y X k := by
  apply Classical.byContradiction
  intro no
  apply h
  intro X hn k hk ha
  exact Nat.le_of_not_gt (fun hl => no ⟨X, k, hn, hk, ha, hl⟩)

theorem delSimple (hs : Simple G) : Simple (deleteEdge G x y) := by
  refine ⟨fun v h => hs.1 v h.1, ?_⟩
  intro a b h
  exact ⟨hs.2 _ _ h.1, fun d => h.2 (d.elim
    (fun z => Or.inr ⟨z.2, z.1⟩) (fun z => Or.inl ⟨z.2, z.1⟩))⟩

theorem separated (hs : Simple G) (ht : Tough G p q)
    (h : Witness G p q x y X k) :
    x ∉ X ∧ y ∉ X ∧ ¬ Reach (deleteEdge G x y) X x y := by
  have bad : ¬ AtLeast G X k := fun a =>
    Nat.not_lt_of_ge (ht X h.nodup k h.many a) h.loss
  have need : ¬ (x ∉ X → y ∉ X → Reach (deleteEdge G x y) X x y) := by
    intro path
    apply bad
    refine transfer (delSimple hs) h.parts id id
      (fun _ h => h) (fun _ h => h) ?_ (fun _ h => .refl h)
    intro a b ha hb e
    by_cases d : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    · rcases d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact path ha hb
      · exact rev (delSimple hs) (path hb ha)
    · exact .step (.refl ha) ⟨e,d⟩ hb
  exact ⟨fun h => need (fun ha _ => False.elim (ha h)),
         fun h => need (fun _ hb => False.elim (hb h)),
         fun pth => need (fun _ _ => pth)⟩

theorem common (hs : Simple G) (ht : Tough G p q)
    (h : Witness G p q x y X k) (hx : G x w) (hy : G w y) : w ∈ X := by
  obtain ⟨ax, ay, apart⟩ := separated hs ht h
  have wx : w ≠ x := by rintro rfl; exact hs.1 _ hx
  have wy : w ≠ y := by rintro rfl; exact hs.1 _ hy
  apply Classical.byContradiction
  intro hw
  apply apart
  have first : deleteEdge G x y x w := ⟨hx, fun d => d.elim
    (fun a => wy a.2) (fun a => wx a.2)⟩
  have last : deleteEdge G x y w y := ⟨hy, fun d => d.elim
    (fun a => wx a.1) (fun a => wy a.1)⟩
  exact .step (.step (.refl ax) first hw) last ay

/-- For a simplicial common neighbour w, replacing w in the cut by x
    rules out every surviving neighbour of x in the edge-deleted graph. -/
theorem isolatedLeft (hs : Simple G) (ht : Tough G p q)
    (h : Witness G p q x y X k) (hx : G x w) (hy : G w y)
    (simplicial : ∀ u v, G w u → G w v → u ≠ v → G u v)
    (hz : z ∉ X) (e : deleteEdge G x y x z) : False := by
  obtain ⟨ax, ay, _⟩ := separated hs ht h
  have hw := common hs ht h hx hy
  have zx : z ≠ x := by rintro rfl; exact hs.1 _ e.1
  let Y := x :: X.erase w
  have yn : Y.Nodup :=
    List.nodup_cons.mpr ⟨fun hm => ax (List.mem_of_mem_erase hm), h.nodup.erase w⟩
  have yl : Y.length = X.length := by
    have pos : 0 < X.length := List.length_pos_of_mem hw
    simp only [Y, List.length_cons, List.length_erase_of_mem hw]
    omega
  have old : ∀ u, u ∉ Y → u ≠ w → u ∉ X := by
    intro u hu ne mem
    exact hu (List.mem_cons.mpr (Or.inr (h.nodup.mem_erase_iff.mpr ⟨ne,mem⟩)))
  have notx : ∀ u, u ∉ Y → u ≠ x := fun _ h eq => h (List.mem_cons.mpr (.inl eq))
  have only : ∀ u, u ∉ Y → G w u → u = y := by
    intro u hu wu
    apply Classical.byContradiction
    intro uy
    have uw : u ≠ w := by rintro rfl; exact hs.1 _ wu
    exact old u hu uw (common hs ht h
      (simplicial x u (hs.2 _ _ hx) wu (notx u hu).symm) (simplicial u y wu hy uy))
  let f := fun u => if u = x then z else u
  let g := fun u => if u = w then y else u
  have hf : ∀ u, u ∉ X → f u ∉ Y := by
    intro u hu
    by_cases a : u = x
    · simp [f, a, Y, zx, show z ∉ X.erase w from fun m => hz (List.mem_of_mem_erase m)]
    · simp [f, a, Y, show u ∉ X.erase w from fun m => hu (List.mem_of_mem_erase m)]
  have hg : ∀ u, u ∉ Y → g u ∉ X := by
    intro u hu
    by_cases a : u = w
    · simpa [g,a] using ay
    · simpa [g,a] using old u hu a
  have back : ∀ u, u ∉ X → Reach (deleteEdge G x y) X u (g (f u)) := by
    intro u hu
    by_cases a : u = x
    · have zw : z ≠ w := fun eq => hz (eq ▸ hw)
      subst u
      simpa [g,f,zw] using (Reach.step (.refl ax) e hz)
    · have uw : u ≠ w := fun eq => hu (eq ▸ hw)
      simpa [g,f,a,uw] using (Reach.refl (G := deleteEdge G x y) hu)
  have he : ∀ u v, u ∉ Y → v ∉ Y → G u v → Reach (deleteEdge G x y) X (g u) (g v) := by
    intro u v hu hv adj
    by_cases a : u = w
    · subst u
      have ve := only v hv adj
      have eq : g w = g v := by simp [g,ve.symm]
      rw [eq]
      exact .refl (hg v hv)
    by_cases b : v = w
    · subst v
      have ue := only u hu (hs.2 _ _ adj)
      have eq : g w = g u := by simp [g,ue.symm]
      rw [eq]
      exact .refl (hg u hu)
    have de : deleteEdge G x y u v := ⟨adj,fun d => d.elim
      (fun t => notx u hu t.1) (fun t => notx v hv t.2)⟩
    simpa [g,a,b] using (Reach.step (.refl (old u hu a)) de (old v hv b))
  have moved : AtLeast G Y k := transfer (delSimple hs) h.parts f g hf hg he back
  have bound := ht Y yn k h.many moved
  rw [yl] at bound
  exact Nat.not_lt_of_ge bound h.loss

theorem isolated (hs : Simple G) (ht : Tough G p q)
    (h : Witness G p q x y X k) (hx : G x w) (hy : G w y)
    (simplicial : ∀ u v, G w u → G w v → u ≠ v → G u v) :
    ∀ z, z ∉ X → ¬ deleteEdge G x y x z ∧ ¬ deleteEdge G x y y z := by
  have flip : deleteEdge G y x = deleteEdge G x y := by
    funext a b
    simp only [deleteEdge, or_comm]
  have h' : Witness G p q y x X k :=
    ⟨h.nodup, h.many, by rw [flip]; exact h.parts, h.loss⟩
  intro u hu
  refine ⟨isolatedLeft hs ht h hx hy simplicial hu, ?_⟩
  rw [← flip]
  exact isolatedLeft hs ht h' (hs.2 _ _ hy) (hs.2 _ _ hx) simplicial hu

end Local

namespace Counting

variable {α β : Type}

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_mul (xs : List α) (f : α → Nat) (a : Nat) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    rw [ih]

theorem total_mono (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y l ih =>
      simp [total] at *
      exact ih
  | cons x l ih =>
    change total ys (f x) + total l (fun a => total ys (f a)) =
      total ys (fun y => f x y + total l (fun a => f a y))
    rw [total_add, ih]

theorem total_bound (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, f x < b) : total xs f + xs.length ≤ xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.sum_cons, List.map_cons, List.length_cons,
      Nat.succ_mul] at *
    omega

/-- A row is a path indicator. The node list can be restricted to D_a. -/
def mass (nodes : List β) (w : β → Nat) (r : β → Nat) : Nat :=
  total nodes (fun u => r u * w u)

/-- Equations (8), (9), the double covering, and the closing lower bound
    of Section 5 cannot hold simultaneously. All weights are scaled by q. -/
theorem impossible (p q : Nat) (leaves : List α) (nodes : List β)
    (w : β → Nat) (C P : α → β → Nat)
    (nonempty : 0 < leaves.length)
    (short : ∀ i ∈ leaves, mass nodes w (C i) < 2*p)
    (long : ∀ i ∈ leaves, mass nodes w (P i) < 2*p + 2*q)
    (cover : ∀ u ∈ nodes, 2 ≤ total leaves (fun i => C i u + P i u))
    (lower : leaves.length * (2*p + q) ≤ total nodes w) : False := by
  let a := fun i u => (C i u + P i u) * w u
  have pair : ∀ i ∈ leaves, total nodes (a i) < (2*p+q)*2 := by
    intro i hi
    have hc := short i hi
    have hp := long i hi
    simp only [a, Nat.add_mul, total_add]
    unfold mass at hc hp
    omega
  have upper := total_bound leaves (fun i => total nodes (a i)) _ pair
  rw [swap leaves nodes a, ← Nat.mul_assoc] at upper
  have low := total_mono nodes (fun u => w u * 2)
    (fun u => total leaves (fun i => a i u)) (by
      intro u hu
      simp only [a, total_mul]
      rw [Nat.mul_comm (w u)]
      exact Nat.mul_le_mul_right (w u) (cover u hu))
  rw [total_mul] at low
  omega

end Counting

end ChordalTough
