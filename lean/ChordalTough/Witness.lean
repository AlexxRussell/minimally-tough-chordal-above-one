module
public import ChordalTough.CliqueTree

/-! Section 2 of the proof. Leaves, separators, and what a witness forces. -/
@[expose] public section
namespace ChordalTough
open Counting

variable {n : Nat} {G : Rel n} {p q : Nat}

theorem score_congr {U V : VSet n} (h : ∀ v, U v ↔ V v) : score G p q U = score G p q V := by
  have : U = V := funext (fun v => propext (h v))
  rw [this]

/-- Two nonempty separated sets have total score at most q n. -/
theorem separated_score (hs : Simple G) (ht : Tough G p q) {A B : VSet n} {x y : Fin n}
    (sep : ∀ a b, A a → B b → a ≠ b ∧ ¬ G a b) (hx : A x) (hy : B y) :
    score G p q A + score G p q B ≤ q * n := by
  refine Nat.le_trans (score_separated hs (U := fun v => A v ∨ B v) (fun _ => Iff.rfl) sep)
    (tough_score hs ht (x := x) (y := y) (.inl hx) (.inr hy) (fun hc => ?_))
  have := (Conn.lift (A := A) (B := fun v => A v ∨ B v) (H := G) hx (by
    intro a b ha _ hb e
    rcases hb with hb | hb
    · exact ⟨hb, .inl hb, e⟩
    · exact absurd e (sep a b ha hb).2) (.inl hx) hc).1
  exact (sep y y this hy).1 rfl

namespace Tree

variable {T : Tree G (All n)} {a b c h i j u v w x y : Fin n}

theorem apart (hs : Simple G) (H : ∀ a, T.Q a u → ¬ T.Q a v) : u ≠ v ∧ ¬ G u v := by
  constructor
  · rintro rfl
    exact H _ (T.top_bag u trivial) (T.top_bag u trivial)
  · intro e
    obtain ⟨a, h1, h2⟩ := T.adj_bag hs e
    exact H a h1 h2

/-- A nonroot node without children. -/
def Leaf (T : Tree G (All n)) (i : Fin n) : Prop :=
  T.node i ∧ i ≠ T.root ∧ ∀ c, T.node c → c ≠ T.root → T.par c ≠ i

/-- The common vertices of the bag at i and the bag at its parent. -/
def Sep (T : Tree G (All n)) (i : Fin n) : VSet n := fun v => T.Q i v ∧ T.Q (T.par i) v

def Child (T : Tree G (All n)) (b a : Fin n) : Prop := T.node b ∧ b ≠ T.root ∧ T.par b = a

theorem Up.last (e : T.Up b a) : b = a ∨ ∃ c, T.Child c a ∧ T.Up b c := by
  cases e with
  | refl => exact .inl rfl
  | step e hr => exact .inr ⟨_, ⟨e.nodes.2, hr, rfl⟩, e⟩

theorem Leaf.up (hi : T.Leaf i) (e : T.Up b i) : b = i := by
  rcases e.last with h | ⟨c, hc, _⟩
  · exact h
  · exact absurd hc.2.2 (hi.2.2 c hc.1 hc.2.1)

theorem Child.up (hb : T.Child b a) : T.Up b a := hb.2.2 ▸ .step (.refl hb.1) hb.2.1

theorem Child.not_up (hb : T.Child b a) : ¬ T.Up a b := by
  intro e
  have := e.rank_le
  have h := T.par_rank b hb.1 hb.2.1
  rw [hb.2.2] at h
  omega

/-- Distinct siblings have disjoint subtrees. -/
theorem Child.unique (hb : T.Child b a) (hc : T.Child c a) (e : T.Up u b) (f : T.Up u c) :
    b = c := by
  rcases e.total f with h | h
  · rcases h.first with h | ⟨_, h⟩
    · exact h
    · rw [hb.2.2] at h; exact absurd h hc.not_up
  · rcases h.first with h | ⟨_, h⟩
    · exact h.symm
    · rw [hc.2.2] at h; exact absurd h hb.not_up

theorem root_up (e : T.Up T.root a) : a = T.root := by
  rcases e.first with h | h
  · exact h.symm
  · exact absurd rfl h.1

theorem leaf_below (ha : T.node a) (hr : a ≠ T.root) : ∃ i, T.Leaf i ∧ T.Up i a := by
  obtain ⟨i, hi, hm⟩ := exists_max (fun b => T.Up b a) T.rank ⟨a, .refl ha⟩
  refine ⟨i, ⟨hi.nodes.1, ?_, ?_⟩, hi⟩
  · rintro rfl
    exact hr (root_up hi)
  · intro c hc hcr e
    have h1 := T.par_rank c hc hcr
    have h2 := hm c (Up.trans (e ▸ .step (.refl hc) hcr) hi)
    rw [e] at h1
    omega

theorem leaf_exists (hn : Noncomplete G) (ha : T.node a) : ∃ i, T.Leaf i ∧ T.Up i a := by
  by_cases hr : a = T.root
  · have : ∃ b, T.node b ∧ b ≠ T.root := by
      apply Classical.byContradiction
      intro no
      have all : ∀ v, T.Q T.root v := by
        intro v
        have h := T.top_bag v trivial
        have e : T.top v = T.root := Classical.byContradiction
          (fun e => no ⟨_, T.bag_node _ _ h, e⟩)
        exact e ▸ h
      obtain ⟨v, w, hvw, h⟩ := hn
      exact h (T.clique _ v w (all v) (all w) hvw)
    obtain ⟨b, hb, hbr⟩ := this
    obtain ⟨i, hi, _⟩ := leaf_below hb hbr
    exact ⟨i, hi, hr ▸ up_root hi.1⟩
  · exact leaf_below ha hr

theorem conf_or (hq : T.Q i v) (nc : ¬ T.Conf i v) : i ≠ T.root ∧ T.Q (T.par i) v := by
  apply T.up i v hq
  intro e
  exact nc (show T.Up (T.top v) i from e ▸ .refl (T.bag_node _ _ hq))

/-- A vertex of the parent bag outside the bag at i misses the subtree below i. -/
theorem misses (hi : T.node i) (hr : i ≠ T.root) (h1 : T.Q (T.par i) v) (h2 : ¬ T.Q i v) :
    ∀ a, T.Q a v → ¬ T.Up a i := by
  intro a ha e
  apply h2 (cross ha e _)
  intro hc
  have := ((up_top h1).trans hc).rank_le
  have := T.par_rank i hi hr
  omega

theorem conf_of_priv (h1 : T.Q i v) (h2 : ¬ T.Q (T.par i) v) : T.Conf i v :=
  Classical.byContradiction (fun nc => h2 (conf_or h1 nc).2)

/-- Every tree edge separator has scaled size at least 2 p. -/
theorem sep_big (hs : Simple G) (ht : Tough G p q) (hi : T.node i) (hr : i ≠ T.root) :
    2 * p ≤ q * card (T.Sep i) := by
  obtain ⟨x, hx, hx'⟩ := T.down_ne i hi hr
  obtain ⟨y, hy, hy'⟩ := T.up_ne i hi hr
  have hyc : ¬ T.Conf i y := fun hc =>
    misses hi hr hy hy' _ (T.top_bag y trivial) hc
  have key := separated_score (A := fun v => ¬ T.Sep i v ∧ T.Conf i v)
    (B := fun v => ¬ T.Sep i v ∧ ¬ T.Conf i v) (x := x) (y := y) hs ht (by
      intro u v hu hv
      apply apart hs
      intro a ha ha'
      have := cross ha' ((up_top ha).trans hu.2) hv.2
      exact hv.1 ⟨this, (conf_or this hv.2).2⟩)
    ⟨fun h => hx' h.2, conf_of_priv hx hx'⟩ ⟨fun h => hy' h.1, hyc⟩
  have h1 := score_nonempty (G := G) (p := p) (q := q)
    (U := fun v => ¬ T.Sep i v ∧ T.Conf i v) (x := x) ⟨fun h => hx' h.2, conf_of_priv hx hx'⟩
  have h2 := score_nonempty (G := G) (p := p) (q := q)
    (U := fun v => ¬ T.Sep i v ∧ ¬ T.Conf i v) (x := y) ⟨fun h => hy' h.1, hyc⟩
  have h3 : card (fun v => ¬ T.Sep i v) ≤ card (fun v => ¬ T.Sep i v ∧ T.Conf i v) +
      card (fun v => ¬ T.Sep i v ∧ ¬ T.Conf i v) := card_union_le (fun v hv => by
    by_cases h : T.Conf i v
    · exact .inl ⟨hv, h⟩
    · exact .inr ⟨hv, h⟩)
  have h4 := card_compl (T.Sep i)
  have h5 := Nat.mul_le_mul_left q h3
  have h6 : q * card (T.Sep i) + q * card (fun v => ¬ T.Sep i v) = q * n := by
    rw [← Nat.mul_add, h4]
  rw [Nat.mul_add] at h5
  omega

/-- A private vertex of a leaf occurs in no other bag. -/
theorem priv_only (hi : T.Leaf i) (h1 : T.Q i w) (h2 : ¬ T.Q (T.par i) w) :
    ∀ a, T.Q a w → a = i :=
  fun _ ha => hi.up ((up_top ha).trans (conf_of_priv h1 h2))

theorem priv (hi : T.Leaf i) :
    ∃ w, T.Q i w ∧ ¬ T.Q (T.par i) w ∧ ∀ a, T.Q a w → a = i := by
  obtain ⟨w, h1, h2⟩ := T.down_ne i hi.1 hi.2.1
  exact ⟨w, h1, h2, priv_only hi h1 h2⟩

/-- Standing assumptions for the contradiction. -/
structure Ctx (T : Tree G (All n)) (p q : Nat) : Prop where
  hs : Simple G
  hn : Noncomplete G
  hq : 0 < q
  hpq : q < p
  ht : Tough G p q
  bad : ∀ i, T.Leaf i → ∀ x y, T.Sep i x → T.Sep i y → x ≠ y →
    ¬ Tough (deleteEdge G x y) p q

/-- Equations (3), (4), (5) for the pair x, y. -/
structure Data (T : Tree G (All n)) (p q : Nat) (x y : Fin n) (R I : VSet n) : Prop where
  big : q * n < score G p q R + 2 * p + 2 * q
  miss : ∀ a, T.Q a x ∨ T.Q a y → ∀ v, T.Q a v → ¬ R v
  small : q * card I < p + 2 * q
  clq : ∀ u v, I u → I v → u ≠ v → G u v
  five : ∀ v, (∀ a, T.Q a v → T.Q a x ∨ T.Q a y) → I v

theorem card_mem_le (X : List (Fin n)) : card (fun v => v ∈ X) ≤ X.length := by
  obtain ⟨L, hL, hl, hm⟩ := exists_list (fun v => v ∈ X)
  rw [← hl]
  exact List.Nodup.length_le_of_subset hL (fun v hv => (hm v).mp hv)

theorem data_exists (C : Ctx T p q) (hi : T.Leaf i) (hx : T.Sep i x) (hy : T.Sep i y)
    (hxy : x ≠ y) : ∃ R I, Data T p q x y R I := by
  obtain ⟨X, k, hW⟩ := Local.witness (C.bad i hi x y hx hy hxy)
  obtain ⟨w, hw, hw', only⟩ := priv hi
  have hs := C.hs
  have xw : x ≠ w := fun e => hw' (e ▸ hx.2)
  have yw : w ≠ y := fun e => hw' (e ▸ hy.2)
  have nw : ∀ u, G w u → T.Q i u := by
    intro u e
    obtain ⟨a, h1, h2⟩ := T.adj_bag hs e
    exact only a h1 ▸ h2
  have iso := Local.isolated hs C.ht hW (T.clique i x w hx.1 hw xw) (T.clique i w y hw hy.1 yw)
    (fun u v hu hv huv => T.clique i u v (nw u hu) (nw v hv) huv)
  let R : VSet n := fun v => v ∉ X ∧ v ≠ x ∧ v ≠ y
  let I : VSet n := fun v => ∀ u, R u → v ≠ u ∧ ¬ G v u
  have miss : ∀ a, T.Q a x ∨ T.Q a y → ∀ v, T.Q a v → ¬ R v := by
    intro a ha v hv hR
    rcases ha with ha | ha
    · exact (iso v hR.1).1 ⟨T.clique a x v ha hv hR.2.1.symm, fun d => d.elim
        (fun d => hR.2.2 d.2) (fun d => hxy d.1)⟩
    · exact (iso v hR.1).2 ⟨T.clique a y v ha hv hR.2.2.symm, fun d => d.elim
        (fun d => hxy d.1.symm) (fun d => hR.2.1 d.2)⟩
  have five : ∀ v, (∀ a, T.Q a v → T.Q a x ∨ T.Q a y) → I v := by
    intro v hv u hu
    exact apart hs (fun a ha ha' => miss a (hv a ha) u ha' hu)
  have count : k ≤ comp G R + 2 := by
    obtain ⟨r, hr, hsep⟩ := hW.parts
    have same : ∀ i j, r i = r j → i = j := by
      intro i j e
      apply Classical.byContradiction
      intro h
      exact hsep i j h (e ▸ .refl (hr i))
    have ex : ∀ i, ∃ z, (r i = x ∧ z = x) ∨ (r i = y ∧ z = y) ∨
        (Lead G R z ∧ Conn G R z (r i)) := by
      intro i
      by_cases h1 : r i = x
      · exact ⟨x, .inl ⟨h1, rfl⟩⟩
      · by_cases h2 : r i = y
        · exact ⟨y, .inr (.inl ⟨h2, rfl⟩)⟩
        · obtain ⟨l, hl⟩ := exists_lead (G := G) (U := R) (r i) ⟨hr i, h1, h2⟩
          exact ⟨l, .inr (.inr hl)⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ex
    have nx : ¬ Lead G R x := fun h => h.1.2.1 rfl
    have ny : ¬ Lead G R y := fun h => h.1.2.2 rfl
    have inj : ∀ i j, f i = f j → i = j := by
      intro i j e
      have hi := hf i
      have hj := hf j
      rw [← e] at hj
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
      · exact same i j (a.trans a'.symm)
      · exact absurd (b.symm.trans b') hxy
      · exact absurd (b ▸ a') nx
      · exact absurd (b'.symm.trans b) hxy
      · exact same i j (a.trans a'.symm)
      · exact absurd (b ▸ a') ny
      · exact absurd (b' ▸ a) nx
      · exact absurd (b' ▸ a) ny
      · apply Classical.byContradiction
        intro h
        have c := (b.symm hs).trans b'
        have c' := (Conn.lift (A := R) (B := R) (H := deleteEdge G x y) c.live.1
          (fun u v hu _ hv e => ⟨hv, hv, e, fun d => d.elim
            (fun d => hu.2.1 d.1) (fun d => hu.2.2 d.1)⟩) c.live.1 c).2
        exact hsep i j h (reach_of_conn (fun v hv => hv.1) c')
    have h1 := card_inj (S := fun z => z = x ∨ (z = y ∨ Lead G R z)) f inj (by
      intro i
      rcases hf i with h | h | h
      · exact .inl h.2
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.1))
    have h2 := card_union_le (S := fun z => z = x ∨ (z = y ∨ Lead G R z)) (A := fun z => z = x)
      (B := fun z => z = y ∨ Lead G R z) (fun _ h => h)
    have h3 := card_union_le (S := fun z => z = y ∨ Lead G R z) (A := fun z => z = y)
      (B := Lead G R) (fun _ h => h)
    rw [card_single] at h2 h3
    unfold comp
    omega
  have big : q * n < score G p q R + 2 * p + 2 * q := by
    have h1 := card_compl R
    have h2 := card_union_le (S := fun v => ¬ R v) (A := fun v => v ∈ X)
      (B := fun v => v = x ∨ v = y) (by
        intro v hv
        apply Classical.byContradiction
        intro h
        exact hv ⟨fun a => h (.inl a), fun a => h (.inr (.inl a)), fun a => h (.inr (.inr a))⟩)
    have h3 := card_union_le (S := fun v => v = x ∨ v = y) (A := fun v => v = x)
      (B := fun v => v = y) (fun _ h => h)
    rw [card_single, card_single] at h3
    have h4 := card_mem_le X
    have h5 := Nat.mul_le_mul_left q (show n ≤ card R + X.length + 2 by omega)
    have h6 := Nat.mul_le_mul_left p count
    have h7 := hW.loss
    rw [Nat.mul_add, Nat.mul_add] at h5
    rw [Nat.mul_add] at h6
    unfold score
    omega
  have clq : ∀ u v, I u → I v → u ≠ v → G u v := by
    intro u v hu hv huv
    apply Classical.byContradiction
    intro hna
    have h1 := separated_score (A := fun z => z = u) (B := fun z => R z ∨ z = v)
      (x := u) (y := v) hs C.ht (by
        rintro a b rfl (hb | rfl)
        · exact hu b hb
        · exact ⟨huv, hna⟩) rfl (.inr rfl)
    have h2 := score_separated (p := p) (q := q) hs (U := fun z => R z ∨ z = v) (A := R)
      (B := fun z => z = v) (fun _ => Iff.rfl) (by
        rintro a b ha rfl
        exact ⟨(hv a ha).1.symm, fun e => (hv a ha).2 (hs.2 _ _ e)⟩)
    have h3 := score_nonempty (G := G) (p := p) (q := q) (U := fun z => z = u) (x := u) rfl
    have h4 := score_nonempty (G := G) (p := p) (q := q) (U := fun z => z = v) (x := v) rfl
    rw [card_single] at h3 h4
    omega
  refine ⟨R, I, big, miss, ?_, clq, five⟩
  have ne : ∃ r, R r := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v, w, hvw, h⟩ := C.hn
    exact h (clq v w (fun u hu => absurd ⟨u, hu⟩ no) (fun u hu => absurd ⟨u, hu⟩ no) hvw)
  obtain ⟨r, hr⟩ := ne
  have Ix : I x := five x (fun _ h => .inl h)
  have h1 := separated_score hs C.ht (A := I) (B := R) (fun a b ha hb => ha b hb) Ix hr
  have h2 := score_nonempty (G := G) (p := p) (q := q) (U := I) Ix
  omega

theorem sep_two (C : Ctx T p q) (hi : T.Leaf i) : 2 ≤ card (T.Sep i) := by
  apply Nat.le_of_not_lt
  intro h
  have h1 := sep_big C.hs C.ht hi.1 hi.2.1
  have h2 := Nat.mul_le_mul_left q (show card (T.Sep i) ≤ 1 by omega)
  have := C.hpq
  omega

theorem leaf_big (C : Ctx T p q) (hi : T.Leaf i) : 2 * p + q ≤ q * card (T.Q i) := by
  obtain ⟨w, h1, h2, _⟩ := priv hi
  have h3 := Nat.mul_le_mul_left q
    (card_lt (S := T.Sep i) (T := T.Q i) (fun _ h => h.1) h1 (fun h => h2 h.2))
  have h4 := sep_big C.hs C.ht hi.1 hi.2.1
  rw [Nat.mul_add] at h3
  omega

/-- Leaf bags are pairwise disjoint. -/
theorem leaf_disjoint (C : Ctx T p q) (hi : T.Leaf i) (hj : T.Leaf j) (hij : i ≠ j)
    (h1 : T.Q i x) (h2 : T.Q j x) : False := by
  have hx : T.Sep i x := ⟨h1, Classical.byContradiction (fun h =>
    hij (priv_only hi h1 h j h2).symm)⟩
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_card (sep_two C hi) x
  obtain ⟨R, I, D⟩ := data_exists C hi hx hy hyx.symm
  obtain ⟨w, hw, _, ow⟩ := priv hi
  obtain ⟨z, hz, _, oz⟩ := priv hj
  have ap := apart (T := T) C.hs (u := w) (v := z)
    (fun a ha ha' => hij ((ow a ha).symm.trans (oz a ha')))
  exact ap.2 (D.clq w z (D.five w (fun a ha => .inl (ow a ha ▸ h1)))
    (D.five z (fun a ha => .inl (oz a ha ▸ h2))) ap.1)

/-- A separator vertex whose support reaches highest. -/
theorem high_exists (C : Ctx T p q) (hi : T.Leaf i) :
    ∃ x, T.Sep i x ∧ ∀ y, T.Q i y → T.Up (T.top y) (T.top x) := by
  obtain ⟨x, hx, hm⟩ := exists_min (T.Sep i) (fun v => T.rank (T.top v)) (by
    obtain ⟨b, hb, _⟩ := exists_ne_of_card (sep_two C hi) i
    exact ⟨b, hb⟩)
  refine ⟨x, hx, fun y hy => ?_⟩
  by_cases h : T.Q (T.par i) y
  · rcases (up_top hy).total (up_top hx.1) with e | e
    · exact e
    · by_cases e' : T.top x = T.top y
      · rw [e']; exact .refl e.nodes.2
      · have := e.rank_lt e'
        have := hm y ⟨hy, h⟩
        omega
  · have := priv_only hi hy h _ (T.top_bag y trivial)
    rw [this]
    exact up_top hx.1

/-- Exactly one leaf lies below c (at most one is recorded here). -/
def Term (T : Tree G (All n)) (c : Fin n) : Prop :=
  ∀ i j, T.Leaf i → T.Leaf j → T.Up i c → T.Up j c → i = j

/-- Two separator vertices reach above every terminal ancestor. -/
theorem reach_two (C : Ctx T p q) (hi : T.Leaf i) (hc : T.Term c) (e : T.Up i c) :
    ∃ x y, T.Sep i x ∧ T.Sep i y ∧ x ≠ y ∧ ¬ T.Conf c x ∧ ¬ T.Conf c y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x, hx, hm⟩ := high_exists C hi
  have low : ∀ v, T.Q i v → v ≠ x → T.Conf c v := by
    intro v hv hvx
    by_cases h : T.Q (T.par i) v
    · by_cases hcx : T.Conf c x
      · exact (hm v hv).trans hcx
      · exact Classical.byContradiction (fun hcv =>
          no ⟨x, v, hx, ⟨hv, h⟩, hvx.symm, hcx, hcv⟩)
    · exact Up.trans (conf_of_priv hv h) e
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_card (sep_two C hi) x
  obtain ⟨R, I, D⟩ := data_exists C hi hx hy hyx.symm
  have sub : ∀ v, T.Q i v → I v := by
    intro v hv
    by_cases hvx : v = x
    · exact D.five v (fun a ha => .inl (hvx ▸ ha))
    · refine D.five v (fun a ha => .inl ?_)
      have h1 := up_top ha
      obtain ⟨j, hj, hja⟩ := leaf_exists C.hn (T.bag_node _ _ ha)
      have : j = i := hc j i hj hi (hja.trans (h1.trans (low v hv hvx))) e
      subst this
      exact between hx.1 hja (h1.trans (hm v hv))
  have h1 := Nat.mul_le_mul_left q (card_mono sub)
  have h2 := leaf_big C hi
  have h3 := D.small
  have h4 := C.hpq
  omega

/-- Equation (6), as a score bound. -/
theorem term_small (C : Ctx T p q) (hi : T.Leaf i) (hc : T.Term c) (e : T.Up i c)
    {A : VSet n} (hA : ∀ v, A v → T.Conf c v) : score G p q A < 2 * p := by
  obtain ⟨x, y, hx, hy, hxy, ncx, ncy⟩ := reach_two C hi hc e
  obtain ⟨R, I, D⟩ := data_exists C hi hx hy hxy
  have sub : ∀ v, A v → I v := by
    intro v hv
    refine D.five v (fun a ha => .inl ?_)
    have h1 := (up_top ha).trans (hA v hv)
    obtain ⟨j, hj, hja⟩ := leaf_exists C.hn (T.bag_node _ _ ha)
    have : j = i := hc j i hj hi (hja.trans h1) e
    subst this
    rcases climb hx.1 hja with h | h
    · exact h
    · exact absurd (h.trans h1) ncx
  have h1 := card_disjoint (S := I) (A := A) (B := fun v => v = x ∨ v = y) sub (by
      rintro v (rfl | rfl)
      · exact D.five _ (fun _ h => .inl h)
      · exact D.five _ (fun _ h => .inr h)) (by
      rintro v hv (rfl | rfl)
      · exact ncx (hA _ hv)
      · exact ncy (hA _ hv))
  have h2 := card_two (S := fun v => v = x ∨ v = y) (.inl rfl) (.inr rfl) hxy
  have h3 := Nat.mul_le_mul_left q (show card A + 2 ≤ card I by omega)
  have h4 := score_clique (p := p) (q := q)
    (fun u v hu hv huv => D.clq u v (sub u hu) (sub v hv) huv)
  have h5 := D.small
  rw [Nat.mul_add] at h3
  omega

end Tree
end ChordalTough
