module
public import ChordalTough.PathsWeights

/-! Section 5 of the proof. The double covering, the lower bound, and the theorems. -/
@[expose] public section
namespace ChordalTough
open Counting

variable {n : Nat} {G : Rel n} {p q : Nat}

theorem total_two {α : Type} (xs : List α) (f : α → Nat) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (h : a ≠ b) : f a + f b ≤ total xs f := by
  induction xs with
  | nil => simp at ha
  | cons c l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with e | ha' <;> rcases List.mem_cons.mp hb with e' | hb'
    · exact absurd (e.trans e'.symm) h
    · have := total_mem_le l f hb'; rw [e]; omega
    · have := total_mem_le l f ha'; rw [e']; omega
    · have := ih ha' hb'; omega

namespace Tree

variable {T : Tree G (All n)} {a b c h i j t u v w x y : Fin n}

/-- The union of leaf bags is large. -/
theorem bags (C : Ctx T p q) : ∀ L : List (Fin n), L.Nodup → (∀ i ∈ L, T.Leaf i) →
    L.length * (2 * p + q) ≤ q * card (fun v => ∃ i, i ∈ L ∧ T.Q i v) := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons c l ih =>
    intro nd hL
    have nd' := List.nodup_cons.mp nd
    have IH := ih nd'.2 (fun i hi => hL i (by simp [hi]))
    have hc := hL c (by simp)
    have h1 := card_disjoint (S := fun v => ∃ i, i ∈ c :: l ∧ T.Q i v) (A := T.Q c)
      (B := fun v => ∃ i, i ∈ l ∧ T.Q i v) (fun v h => ⟨c, by simp, h⟩)
      (by rintro v ⟨i, hi, h⟩; exact ⟨i, by simp [hi], h⟩)
      (by
        rintro v h ⟨i, hi, h'⟩
        exact leaf_disjoint C hc (hL i (by simp [hi])) (fun e => nd'.1 (e ▸ hi)) h h')
    have h2 := Nat.mul_le_mul_left q h1
    have h3 := leaf_big C hc
    rw [Nat.mul_add] at h2
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A path with top t from a leaf below b that is not confined below b passes the parent. -/
theorem passes (hb : T.Child b u) (h1 : T.Up i b) (h2 : ¬ T.Up t b) (h3 : T.Up i t) :
    T.Up u t := by
  rcases h1.total h3 with h | h
  · rcases h.first with h' | ⟨_, h'⟩
    · exact absurd (h' ▸ .refl h1.nodes.2) h2
    · rw [hb.2.2] at h'; exact h'
  · exact absurd h h2

theorem contradiction (C : Ctx T p q) : False := by
  -- a highest separator vertex for each leaf
  have ex : ∀ i, ∃ x, T.Leaf i → T.Sep i x ∧ ∀ y, T.Q i y → T.Up (T.top y) (T.top x) := by
    intro i
    by_cases hi : T.Leaf i
    · obtain ⟨x, hx⟩ := high_exists C hi
      exact ⟨x, fun _ => hx⟩
    · exact ⟨i, fun h => absurd h hi⟩
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice ex
  let t : Fin n → Fin n := fun i => T.top (X i)
  have it : ∀ i, T.Leaf i → T.Up i (t i) := fun i hi => up_top (hX i hi).1.1
  have above : ∀ i u, T.Leaf i → T.Term u → T.Up i u → ¬ T.Up (t i) u := by
    intro i u hi hu e h
    obtain ⟨x, _, hx, _, _, hc, _⟩ := reach_two C hi hu e
    exact hc (((hX i hi).2 x hx.1).trans h)
  have rootCore : ¬ T.Term T.root := by
    intro h
    obtain ⟨i, hi, e⟩ := leaf_exists C.hn T.root_node
    exact above i _ hi h e (up_root (it i hi).nodes.2)
  -- the deepest core node above which at most one descendant leaf continues
  obtain ⟨a, ⟨ha, hac, hone⟩, deepest⟩ := exists_max (fun a => T.node a ∧ ¬ T.Term a ∧
      ∀ i j, T.Leaf i → T.Leaf j → (T.Up i a ∧ ¬ T.Up (t i) a) →
        (T.Up j a ∧ ¬ T.Up (t j) a) → i = j) T.rank
    ⟨T.root, T.root_node, rootCore, fun i j hi _ h _ =>
      absurd (up_root (it i hi).nodes.2) h.2⟩
  obtain ⟨J, ndJ, memJ, _⟩ := total_list (fun i => T.Leaf i ∧ T.Up i a)
  obtain ⟨D, _, memD, totD⟩ := total_list (fun u => T.Up u a)
  have coreTwo : ∀ u, ¬ T.Term u → ∃ i j, T.Leaf i ∧ T.Leaf j ∧ T.Up i u ∧ T.Up j u ∧ i ≠ j := by
    intro u hu
    apply Classical.byContradiction
    intro no
    exact hu (fun i j hi hj h1 h2 => Classical.byContradiction (fun h =>
      no ⟨i, j, hi, hj, h1, h2, h⟩))
  -- every core node below a lies on two of the long paths
  have double : ∀ u, T.Up u a → ¬ T.Term u → ∃ i j, T.Leaf i ∧ T.Leaf j ∧ i ≠ j ∧
      T.Up i u ∧ T.Up j u ∧ T.Up u (t i) ∧ T.Up u (t j) := by
    intro u hua hu
    by_cases hch : ∃ b, T.Child b u ∧ ¬ T.Term b
    · obtain ⟨b, hb, hbt⟩ := hch
      have hr := T.par_rank b hb.1 hb.2.1
      rw [hb.2.2] at hr
      have hr' := hua.rank_le
      apply Classical.byContradiction
      intro no
      have := deepest b ⟨hb.1, hbt, fun i j hi hj h1 h2 => Classical.byContradiction (fun h =>
        no ⟨i, j, hi, hj, h, h1.1.trans hb.up, h2.1.trans hb.up,
          passes hb h1.1 h1.2 (it i hi), passes hb h2.1 h2.2 (it j hj)⟩)⟩
      omega
    · obtain ⟨i, j, hi, hj, h1, h2, hij⟩ := coreTwo u hu
      have key : ∀ i, T.Leaf i → T.Up i u → T.Up u (t i) := by
        intro i hi e
        rcases e.last with h | ⟨b, hb, h⟩
        · refine absurd (fun j k hj hk h1 h2 => ?_) hu
          subst h
          exact (hi.up h1).trans (hi.up h2).symm
        · have hbt : T.Term b := Classical.byContradiction (fun h => hch ⟨b, hb, h⟩)
          exact passes hb h (above i b hi hbt h) (it i hi)
      exact ⟨i, j, hi, hj, hij, h1, h2, key i hi h1, key j hj h2⟩
  have conf : ∀ i, T.Leaf i → T.Up (t i) a → ∀ v, T.Q i v → T.Conf a v :=
    fun i hi h v hv => ((hX i hi).2 v hv).trans h
  have lower : J.length * (2 * p + q) ≤ T.F p q a := by
    by_cases hc : ∃ j, T.Leaf j ∧ T.Up j a ∧ ¬ T.Up (t j) a
    · obtain ⟨j, hj, hja, hjt⟩ := hc
      have hr : a ≠ T.root := by
        rintro rfl
        exact hjt (up_root (it j hj).nodes.2)
      have hjJ : j ∈ J := (memJ j).mpr ⟨hj, hja⟩
      have ndL := ndJ.erase j
      have memL : ∀ i, i ∈ J.erase j ↔ i ≠ j ∧ i ∈ J := fun i => ndJ.mem_erase_iff
      have hlen := List.length_erase_of_mem hjJ
      have hpos := List.length_pos_of_mem hjJ
      generalize J.erase j = L at ndL memL hlen
      have hL : ∀ i ∈ L, T.Leaf i := fun i hi => ((memJ i).mp ((memL i).mp hi).2).1
      have big := bags C L ndL hL
      obtain ⟨w, hw, hw', only⟩ := priv hj
      have ne : ∃ v, ∃ i, i ∈ L ∧ T.Q i v := by
        obtain ⟨i, k, hi, hk, h1, h2, hik⟩ := coreTwo a hac
        by_cases e : i = j
        · exact ⟨X k, k, (memL k).mpr ⟨fun h => hik (e.trans h.symm), (memJ k).mpr ⟨hk, h2⟩⟩,
            (hX k hk).1.1⟩
        · exact ⟨X i, i, (memL i).mpr ⟨e, (memJ i).mpr ⟨hi, h1⟩⟩, (hX i hi).1.1⟩
      obtain ⟨v, hv⟩ := ne
      have s1 := score_nonempty (G := G) (p := p) (q := q)
        (U := fun v => ∃ i, i ∈ L ∧ T.Q i v) (x := v) hv
      have s2 := score_nonempty (G := G) (p := p) (q := q) (U := fun v => v = w) (x := w) rfl
      rw [card_single] at s2
      have s3 := score_separated (p := p) (q := q) C.hs
        (U := fun v => (∃ i, i ∈ L ∧ T.Q i v) ∨ v = w)
        (A := fun v => ∃ i, i ∈ L ∧ T.Q i v) (B := fun v => v = w) (fun _ => Iff.rfl) (by
          rintro x y ⟨i, hi, hx⟩ rfl
          refine apart (T := T) C.hs (fun b hb hb' => ?_)
          have := only b hb'
          subst this
          exact leaf_disjoint C (hL i hi) hj ((memL i).mp hi).1 hx hb)
      have s4 := F_le (T := T) (p := p) (q := q) hr
        (A := fun v => (∃ i, i ∈ L ∧ T.Q i v) ∨ v = w) (by
          rintro v (⟨i, hi, hx⟩ | rfl)
          · have hi' := (memL i).mp hi
            have hiJ := (memJ i).mp hi'.2
            refine conf i hiJ.1 (Classical.byContradiction (fun h => ?_)) v hx
            exact hi'.1 (hone i j hiJ.1 hj ⟨hiJ.2, h⟩ ⟨hja, hjt⟩)
          · exact Up.trans (conf_of_priv hw hw') hja)
      have e : J.length = L.length + 1 := by omega
      rw [e, Nat.succ_mul]
      omega
    · have hJ : ∀ i ∈ J, T.Leaf i := fun i hi => ((memJ i).mp hi).1
      have big := bags C J ndJ hJ
      by_cases hr : a = T.root
      · rw [hr, F_root]
        have h1 := card_compl (fun v => ∃ i, i ∈ J ∧ T.Q i v)
        exact Nat.le_trans big (Nat.mul_le_mul_left q (by omega))
      · have s4 := F_le (T := T) (p := p) (q := q) hr (A := fun v => ∃ i, i ∈ J ∧ T.Q i v) (by
          rintro v ⟨i, hi, hx⟩
          have hiJ := (memJ i).mp hi
          exact conf i hiJ.1 (Classical.byContradiction (fun h => hc ⟨i, hiJ.1, hiJ.2, h⟩)) v hx)
        have : q * card (fun v => ∃ i, i ∈ J ∧ T.Q i v) ≤
            score G p q (fun v => ∃ i, i ∈ J ∧ T.Q i v) := Nat.le_add_right _ _
        omega
  have restrict : ∀ (r : Fin n → Nat), mass D (T.m p q) r ≤ sum (fun u => r u * T.m p q u) := by
    intro r
    unfold mass
    rw [totD]
    apply sum_mono
    intro u
    by_cases h : T.Up u a
    · rw [ind_pos h]; omega
    · rw [ind_neg h]; omega
  refine impossible p q J D (T.m p q) (fun i u => ind (T.Up i u ∧ T.Term u))
    (fun i u => ind (T.Up i u ∧ T.Up u (t i))) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨i, _, hi, _, h1, _⟩ := coreTwo a hac
    exact List.length_pos_of_mem ((memJ i).mpr ⟨hi, h1⟩)
  · intro i hi
    exact Nat.lt_of_le_of_lt (restrict _) (path_term C ((memJ i).mp hi).1)
  · intro i hi
    have := (memJ i).mp hi
    exact Nat.lt_of_le_of_lt (restrict _) (path_long C this.1 (hX i this.1).1)
  · intro u hu
    have hua := (memD u).mp hu
    by_cases ht : T.Term u
    · obtain ⟨i, hi, e⟩ := leaf_exists C.hn hua.nodes.1
      have hP : T.Up u (t i) := (e.total (it i hi)).resolve_right (above i u hi ht e)
      have := total_mem_le J (fun i => ind (T.Up i u ∧ T.Term u) + ind (T.Up i u ∧ T.Up u (t i)))
        ((memJ i).mpr ⟨hi, e.trans hua⟩)
      simp only [ind_pos (And.intro e ht), ind_pos (And.intro e hP)] at this
      exact this
    · obtain ⟨i, j, hi, hj, hij, h1, h2, h3, h4⟩ := double u hua ht
      have := total_two J (fun i => ind (T.Up i u ∧ T.Term u) + ind (T.Up i u ∧ T.Up u (t i)))
        ((memJ i).mpr ⟨hi, h1.trans hua⟩) ((memJ j).mpr ⟨hj, h2.trans hua⟩) hij
      simp only [ind_pos (And.intro h1 h3), ind_pos (And.intro h2 h4)] at this
      omega
  · rw [totD, mass_sub C.hs C.ht ha]
    exact lower

end Tree

/-- In every rooted clique tree of a noncomplete p/q-tough graph with p/q > 1, some leaf
    separator contains an edge whose deletion preserves toughness. -/
theorem leaf_separator_edge (hs : Simple G) (hn : Noncomplete G) (hq : 0 < q) (hpq : q < p)
    (ht : Tough G p q) (T : Tree G (Tree.All n)) :
    ∃ i x y, T.Leaf i ∧ T.Sep i x ∧ T.Sep i y ∧ x ≠ y ∧ G x y ∧
      Tough (deleteEdge G x y) p q := by
  apply Classical.byContradiction
  intro no
  exact Tree.contradiction (T := T) (p := p) (q := q) ⟨hs, hn, hq, hpq, ht,
    fun i hi x y hx hy hxy h =>
      no ⟨i, x, y, hi, hx, hy, hxy, T.clique i x y hx.1 hy.1 hxy, h⟩⟩

theorem clique_tree_exists (hs : Simple G) (hc : Chordal G) (hn : Noncomplete G) :
    Nonempty (Tree G (Tree.All n)) := by
  obtain ⟨v, _⟩ := hn
  exact exists_tree hs hc _ _ (Nat.le_refl _) ⟨v, trivial⟩

theorem removable_leaf_separator_edge : Removable := by
  intro n G hs hc hn p q hq hpq ht
  obtain ⟨T⟩ := clique_tree_exists hs hc hn
  obtain ⟨_, x, y, _, _, _, _, e, h⟩ := leaf_separator_edge hs hn hq hpq ht T
  exact ⟨x, y, e, h⟩

theorem no_minimally_tough_chordal_above_one : Target :=
  target_of_removable removable_leaf_separator_edge

end ChordalTough
