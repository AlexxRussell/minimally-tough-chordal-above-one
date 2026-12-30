module
public import ChordalTough.Simplicial

/-! Step 2b. Rooted clique trees, their existence, and the support calculus. -/
@[expose] public section
namespace ChordalTough

variable {n : Nat} {G : Rel n}

/-- A rooted clique tree of the graph induced on S. Nodes are labelled by vertices, the parent
    pointer decreases the rank off the root, `Q a v` says that v lies in the bag at a, and
    `top v` is the node of the support of v nearest to the root. The field `up` is the
    connectivity of supports. The fields `helly`, `clique`, `down_ne`, `up_ne` say that the bags
    are the maximal cliques, one node for each. -/
structure Tree (G : Rel n) (S : VSet n) where
  root : Fin n
  node : VSet n
  par : Fin n → Fin n
  rank : Fin n → Nat
  Q : Fin n → Fin n → Prop
  top : Fin n → Fin n
  root_node : node root
  node_sub : ∀ a, node a → S a
  par_node : ∀ a, node a → a ≠ root → node (par a)
  par_rank : ∀ a, node a → a ≠ root → rank (par a) < rank a
  bag_node : ∀ a v, Q a v → node a
  bag_sub : ∀ a v, Q a v → S v
  clique : ∀ a u v, Q a u → Q a v → u ≠ v → G u v
  helly : ∀ K : VSet n, (∀ v, K v → S v) → (∀ u v, K u → K v → u ≠ v → G u v) →
    ∃ a, node a ∧ ∀ v, K v → Q a v
  top_bag : ∀ v, S v → Q (top v) v
  up : ∀ a v, Q a v → a ≠ top v → a ≠ root ∧ Q (par a) v
  down_ne : ∀ a, node a → a ≠ root → ∃ v, Q a v ∧ ¬ Q (par a) v
  up_ne : ∀ a, node a → a ≠ root → ∃ v, Q (par a) v ∧ ¬ Q a v

open Classical in
theorem exists_tree (hs : Simple G) (hc : Chordal G) : ∀ (m : Nat) (S : VSet n),
    card S ≤ m → (∃ v, S v) → Nonempty (Tree G S) := by
  intro m
  induction m with
  | zero =>
    rintro S hS ⟨v, hv⟩
    have := card_pos hv
    omega
  | succ m ih =>
    intro S hS hne
    obtain ⟨w, hwS, hw⟩ := exists_simplicial hs hc hne
    let S' : VSet n := fun v => S v ∧ v ≠ w
    have small : card S' + 1 ≤ card S := card_lt (fun v h => h.1) hwS (fun h => h.2 rfl)
    have hww : ¬ G w w := hs.1 w
    by_cases he : ∃ v, S' v
    · obtain ⟨T⟩ := ih S' (by omega) he
      obtain ⟨b, hb, hKb⟩ := T.helly (fun v => S v ∧ G w v)
        (fun v h => ⟨h.1, fun e => hww (e ▸ h.2)⟩)
        (fun u v hu hv huv => hw u v hu.1 hv.1 hu.2 hv.2 huv)
      have noww : ∀ a, ¬ T.Q a w := fun a h => (T.bag_sub a w h).2 rfl
      have nonode : ¬ T.node w := fun h => (T.node_sub w h).2 rfl
      by_cases hz : ∃ z, T.Q b z ∧ ¬ G w z
      · -- attach a new leaf labelled w below b
        obtain ⟨z, hbz, hwz⟩ := hz
        have nw : ∀ a, T.node a → a ≠ w := fun a h e => nonode (e ▸ h)
        have rw' : T.root ≠ w := nw _ T.root_node
        refine ⟨{
          root := T.root
          node := fun a => T.node a ∨ a = w
          par := fun a => if a = w then b else T.par a
          rank := fun a => if a = w then T.rank b + 1 else T.rank a
          Q := fun a v => if a = w then (v = w ∨ (S v ∧ G w v)) else T.Q a v
          top := fun v => if v = w then w else T.top v
          root_node := .inl T.root_node
          node_sub := ?_, par_node := ?_, par_rank := ?_, bag_node := ?_, bag_sub := ?_
          clique := ?_, helly := ?_, top_bag := ?_, up := ?_, down_ne := ?_, up_ne := ?_ }⟩
        · rintro a (h | h)
          · exact (T.node_sub a h).1
          · exact h ▸ hwS
        · intro a h hr
          by_cases e : a = w
          · simp only [e, ite_true]; exact .inl hb
          · simp only [e, ite_false]
            exact .inl (T.par_node a (h.resolve_right e) hr)
        · intro a h hr
          by_cases e : a = w
          · simp only [e, ite_true, nw b hb, ite_false]; omega
          · have hn := h.resolve_right e
            simp only [e, nw _ (T.par_node a hn hr), ite_false]
            exact T.par_rank a hn hr
        · intro a v h
          by_cases e : a = w
          · exact .inr e
          · simp only [e, ite_false] at h
            exact .inl (T.bag_node a v h)
        · intro a v h
          by_cases e : a = w
          · simp only [e, ite_true] at h
            rcases h with h | h
            · exact h ▸ hwS
            · exact h.1
          · simp only [e, ite_false] at h
            exact (T.bag_sub a v h).1
        · intro a u v hu hv huv
          by_cases e : a = w
          · simp only [e, ite_true] at hu hv
            rcases hu with hu | hu <;> rcases hv with hv | hv
            · exact absurd (hu.trans hv.symm) huv
            · rw [hu]; exact hv.2
            · rw [hv]; exact hs.2 _ _ hu.2
            · exact hw u v hu.1 hv.1 hu.2 hv.2 huv
          · simp only [e, ite_false] at hu hv
            exact T.clique a u v hu hv huv
        · intro K hK hcl
          by_cases hKw : K w
          · refine ⟨w, .inr rfl, fun v hv => ?_⟩
            simp only [ite_true]
            by_cases e : v = w
            · exact .inl e
            · exact .inr ⟨hK v hv, hcl w v hKw hv (Ne.symm e)⟩
          · obtain ⟨a, ha, hKa⟩ := T.helly K
              (fun v hv => ⟨hK v hv, fun e => hKw (e ▸ hv)⟩) hcl
            refine ⟨a, .inl ha, fun v hv => ?_⟩
            simp only [nw a ha, ite_false]
            exact hKa v hv
        · intro v hv
          by_cases e : v = w
          · simp [e]
          · have hq := T.top_bag v ⟨hv, e⟩
            simp only [e, ite_false, nw _ (T.bag_node _ _ hq)]
            exact hq
        · intro a v h hne
          by_cases e : a = w
          · by_cases ev : v = w
            · simp only [ev, ite_true] at hne
              exact absurd e hne
            · simp only [e, ite_true, ev, false_or] at h
              refine ⟨fun h => rw' (h.symm.trans e), ?_⟩
              simp only [e, ite_true, nw b hb, ite_false]
              exact hKb v h
          · simp only [e, ite_false] at h
            have ev : v ≠ w := fun e' => noww a (e' ▸ h)
            simp only [ev, ite_false] at hne
            obtain ⟨hr, hq⟩ := T.up a v h hne
            refine ⟨hr, ?_⟩
            simp only [e, ite_false, nw _ (T.bag_node _ _ hq)]
            exact hq
        · intro a h hr
          by_cases e : a = w
          · refine ⟨w, by simp [e], ?_⟩
            simp only [e, ite_true, nw b hb, ite_false]
            exact noww b
          · have hn := h.resolve_right e
            obtain ⟨v, h1, h2⟩ := T.down_ne a hn hr
            refine ⟨v, ?_, ?_⟩
            · simp only [e, ite_false]; exact h1
            · simp only [e, ite_false, nw _ (T.par_node a hn hr)]; exact h2
        · intro a h hr
          by_cases e : a = w
          · refine ⟨z, ?_, ?_⟩
            · simp only [e, ite_true, nw b hb, ite_false]; exact hbz
            · simp only [e, ite_true]
              rintro (h | h)
              · exact noww b (h ▸ hbz)
              · exact hwz h.2
          · have hn := h.resolve_right e
            obtain ⟨v, h1, h2⟩ := T.up_ne a hn hr
            refine ⟨v, ?_, ?_⟩
            · simp only [e, ite_false, nw _ (T.par_node a hn hr)]; exact h1
            · simp only [e, ite_false]; exact h2
      · -- enlarge the bag at b by w
        have hz' : ∀ z, T.Q b z → G w z := fun z h =>
          Classical.byContradiction (fun h' => hz ⟨z, h, h'⟩)
        refine ⟨{
          root := T.root
          node := T.node
          par := T.par
          rank := T.rank
          Q := fun a v => T.Q a v ∨ (a = b ∧ v = w)
          top := fun v => if v = w then b else T.top v
          root_node := T.root_node
          node_sub := fun a h => (T.node_sub a h).1
          par_node := T.par_node
          par_rank := T.par_rank
          bag_node := ?_, bag_sub := ?_
          clique := ?_, helly := ?_, top_bag := ?_, up := ?_, down_ne := ?_, up_ne := ?_ }⟩
        · rintro a v (h | h)
          · exact T.bag_node a v h
          · exact h.1 ▸ hb
        · rintro a v (h | h)
          · exact (T.bag_sub a v h).1
          · exact h.2 ▸ hwS
        · rintro a u v (hu | hu) (hv | hv) huv
          · exact T.clique a u v hu hv huv
          · rw [hv.2]; exact hs.2 _ _ (hz' u (hv.1 ▸ hu))
          · rw [hu.2]; exact hz' v (hu.1 ▸ hv)
          · exact absurd (hu.2.trans hv.2.symm) huv
        · intro K hK hcl
          by_cases hKw : K w
          · refine ⟨b, hb, fun v hv => ?_⟩
            by_cases e : v = w
            · exact .inr ⟨rfl, e⟩
            · exact .inl (hKb v ⟨hK v hv, hcl w v hKw hv (Ne.symm e)⟩)
          · obtain ⟨a, ha, hKa⟩ := T.helly K
              (fun v hv => ⟨hK v hv, fun e => hKw (e ▸ hv)⟩) hcl
            exact ⟨a, ha, fun v hv => .inl (hKa v hv)⟩
        · intro v hv
          by_cases e : v = w
          · exact .inr ⟨by simp [e], e⟩
          · simp only [e, ite_false]
            exact .inl (T.top_bag v ⟨hv, e⟩)
        · intro a v h hne
          by_cases e : v = w
          · simp only [e, ite_true] at hne
            rcases h with h | h
            · exact absurd (e ▸ h) (noww a)
            · exact absurd h.1 hne
          · simp only [e, ite_false] at hne
            have h' := h.resolve_right (fun h => e h.2)
            obtain ⟨hr, hq⟩ := T.up a v h' hne
            exact ⟨hr, .inl hq⟩
        · intro a h hr
          obtain ⟨v, h1, h2⟩ := T.down_ne a h hr
          exact ⟨v, .inl h1, fun h => h.elim h2 (fun h => noww a (h.2 ▸ h1))⟩
        · intro a h hr
          obtain ⟨v, h1, h2⟩ := T.up_ne a h hr
          exact ⟨v, .inl h1, fun h => h.elim h2 (fun h => noww _ (h.2 ▸ h1))⟩
    · -- a single vertex
      have only : ∀ v, S v → v = w := fun v hv =>
        Classical.byContradiction (fun e => he ⟨v, hv, e⟩)
      exact ⟨{
        root := w
        node := fun a => a = w
        par := fun a => a
        rank := fun _ => 0
        Q := fun a v => a = w ∧ v = w
        top := fun _ => w
        root_node := rfl
        node_sub := fun a h => h ▸ hwS
        par_node := fun a h _ => h
        par_rank := fun a h hr => absurd h hr
        bag_node := fun a v h => h.1
        bag_sub := fun a v h => h.2 ▸ hwS
        clique := fun a u v hu hv huv => absurd (hu.2.trans hv.2.symm) huv
        helly := fun K hK _ => ⟨w, rfl, fun v hv => ⟨rfl, only v (hK v hv)⟩⟩
        top_bag := fun v hv => ⟨rfl, only v hv⟩
        up := fun a v h hne => absurd h.1 hne
        down_ne := fun a h hr => absurd h hr
        up_ne := fun a h hr => absurd h hr }⟩

/-! ### Ancestors and supports -/
namespace Tree

/-- The node set of the whole graph. -/
abbrev All (n : Nat) : VSet n := fun _ => True

variable (T : Tree G (All n))

/-- a is an ancestor of b, or equal to it. -/
inductive Up : Fin n → Fin n → Prop where
  | refl {b} : T.node b → Up b b
  | step {b a} : Up b a → a ≠ T.root → Up b (T.par a)

variable {T} {a b c h i u v : Fin n}

theorem Up.nodes (e : T.Up b a) : T.node b ∧ T.node a := by
  induction e with
  | refl h => exact ⟨h, h⟩
  | step _ hr ih => exact ⟨ih.1, T.par_node _ ih.2 hr⟩

theorem Up.trans (e : T.Up c b) (f : T.Up b a) : T.Up c a := by
  induction f with
  | refl => exact e
  | step _ hr ih => exact .step ih hr

theorem Up.rank_le (e : T.Up b a) : T.rank a ≤ T.rank b := by
  induction e with
  | refl => exact Nat.le_refl _
  | step e hr ih => exact Nat.le_trans (Nat.le_of_lt (T.par_rank _ e.nodes.2 hr)) ih

/-- The first step of a proper ascent. -/
theorem Up.first (e : T.Up b a) : b = a ∨ (b ≠ T.root ∧ T.Up (T.par b) a) := by
  induction e with
  | refl => exact .inl rfl
  | step e hr ih =>
    rcases ih with rfl | ⟨h, h'⟩
    · exact .inr ⟨hr, .refl (T.par_node _ e.nodes.2 hr)⟩
    · exact .inr ⟨h, .step h' hr⟩

theorem Up.rank_lt (e : T.Up b a) (hne : b ≠ a) : T.rank a < T.rank b := by
  rcases e.first with h | ⟨h, h'⟩
  · exact absurd h hne
  · exact Nat.lt_of_le_of_lt h'.rank_le (T.par_rank _ e.nodes.1 h)

theorem Up.antisymm (e : T.Up b a) (f : T.Up a b) : a = b := by
  apply Classical.byContradiction
  intro h
  have := f.rank_lt h
  have := e.rank_le
  omega

/-- Two ancestors of a node are comparable. -/
theorem Up.total (e : T.Up c a) (f : T.Up c b) : T.Up a b ∨ T.Up b a := by
  induction e with
  | refl => exact .inl f
  | step e hr ih =>
    rcases ih with h | h
    · rcases h.first with rfl | ⟨_, h⟩
      · exact .inr (.step (.refl e.nodes.2) hr)
      · exact .inl h
    · exact .inr (.step h hr)

theorem up_root (h : T.node a) : T.Up a T.root := by
  have : ∀ m a, T.node a → T.rank a ≤ m → T.Up a T.root := by
    intro m
    induction m with
    | zero =>
      intro a ha hm
      by_cases e : a = T.root
      · exact e ▸ .refl ha
      · have := T.par_rank a ha e
        omega
    | succ m ih =>
      intro a ha hm
      by_cases e : a = T.root
      · subst e; exact .refl ha
      · have := T.par_rank a ha e
        exact (Up.step (.refl ha) e).trans (ih _ (T.par_node a ha e) (by omega))
  exact this _ a h (Nat.le_refl _)

/-- The support of v lies below its top. -/
theorem up_top (h : T.Q a v) : T.Up a (T.top v) := by
  have : ∀ m a, T.Q a v → T.rank a ≤ m → T.Up a (T.top v) := by
    intro m
    induction m with
    | zero =>
      intro a ha hm
      by_cases e : a = T.top v
      · exact e ▸ .refl (T.bag_node _ _ ha)
      · have := T.par_rank a (T.bag_node _ _ ha) (T.up a v ha e).1
        omega
    | succ m ih =>
      intro a ha hm
      by_cases e : a = T.top v
      · exact e ▸ .refl (T.bag_node _ _ ha)
      · have hu := T.up a v ha e
        have := T.par_rank a (T.bag_node _ _ ha) hu.1
        exact (Up.step (.refl (T.bag_node _ _ ha)) hu.1).trans (ih _ hu.2 (by omega))
  exact this _ a h (Nat.le_refl _)

/-- Climbing from a node of the support stays inside it up to the top. -/
theorem climb (hq : T.Q a v) (e : T.Up a h) : T.Q h v ∨ T.Up (T.top v) h := by
  induction e with
  | refl => exact .inl hq
  | step e hr ih =>
    rename_i d
    rcases ih with ih | ih
    · by_cases h : d = T.top v
      · exact .inr (h ▸ .step (.refl e.nodes.2) hr)
      · exact .inl (T.up _ v ih h).2
    · exact .inr (.step ih hr)

/-- Nodes between a support node and the top contain v. -/
theorem between (hq : T.Q a v) (e : T.Up a h) (f : T.Up h (T.top v)) : T.Q h v := by
  rcases climb hq e with h' | h'
  · exact h'
  · have := h'.antisymm f
    rw [this]
    exact T.top_bag v trivial

/-- Confined to the subtree below h. -/
def Conf (T : Tree G (All n)) (h : Fin n) : VSet n := fun v => T.Up (T.top v) h

/-- If v is not confined below h but meets that subtree then it lies in the bag at h. -/
theorem cross (hq : T.Q a v) (e : T.Up a h) (nc : ¬ T.Conf h v) : T.Q h v :=
  (climb hq e).resolve_right nc

theorem adj_bag (T : Tree G (All n)) (hs : Simple G) (huv : G u v) :
    ∃ a, T.Q a u ∧ T.Q a v := by
  obtain ⟨a, _, ha⟩ := T.helly (fun w => w = u ∨ w = v) (fun _ _ => trivial) (by
    rintro x y (rfl | rfl) (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact huv
    · exact hs.2 _ _ huv
    · exact absurd rfl hxy)
  exact ⟨a, ha u (.inl rfl), ha v (.inr rfl)⟩

end Tree
end ChordalTough
