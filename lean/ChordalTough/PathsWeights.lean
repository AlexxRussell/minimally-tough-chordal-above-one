module
public import ChordalTough.Witness

/-! Sections 3 and 4 of the proof. Node weights, telescoping, and the path bounds (8), (9). -/
@[expose] public section
namespace ChordalTough
open Counting

variable {n : Nat} {G : Rel n} {p q : Nat}

theorem max_score_exists (G : Rel n) (p q : Nat) (V : VSet n) :
    ∃ U : VSet n, (∀ v, U v → V v) ∧
      ∀ U' : VSet n, (∀ v, U' v → V v) → score G p q U' ≤ score G p q U := by
  have bound : ∀ U : VSet n, score G p q U ≤ q * n + p * n := by
    intro U
    have h1 := card_compl U
    have h2 := card_compl (Lead G U)
    have h3 := Nat.mul_le_mul_left q (show card U ≤ n by omega)
    have h4 := Nat.mul_le_mul_left p (show card (Lead G U) ≤ n by omega)
    unfold score comp
    omega
  have : ∀ m (U : VSet n), (∀ v, U v → V v) → q * n + p * n ≤ score G p q U + m →
      ∃ U : VSet n, (∀ v, U v → V v) ∧
        ∀ U' : VSet n, (∀ v, U' v → V v) → score G p q U' ≤ score G p q U := by
    intro m
    induction m with
    | zero => exact fun U hU hm => ⟨U, hU, fun U' _ => by have := bound U'; omega⟩
    | succ m ih =>
      intro U hU hm
      by_cases h : ∃ U' : VSet n, (∀ v, U' v → V v) ∧ score G p q U < score G p q U'
      · obtain ⟨U', hU', hl⟩ := h
        exact ih U' hU' (by omega)
      · exact ⟨U, hU, fun U' hU' => Nat.le_of_not_lt (fun hl => h ⟨U', hU', hl⟩)⟩
  exact this (q * n + p * n) (fun _ => False) (fun _ h => h.elim) (by omega)

/-- Subadditivity over a finite cover. -/
theorem cover_score (A P : VSet n) (B : Fin n → VSet n) (h : ∀ v, A v → ∃ b, P b ∧ B b v) :
    score G p q A ≤ sum (fun b => ind (P b) * score G p q (fun v => A v ∧ B b v)) := by
  have : ∀ L : List (Fin n), score G p q (fun v => A v ∧ ∃ b, b ∈ L ∧ P b ∧ B b v) ≤
      total L (fun b => ind (P b) * score G p q (fun v => A v ∧ B b v)) := by
    intro L
    induction L with
    | nil =>
      rw [score_empty (fun v hv => by obtain ⟨_, b, hb, _⟩ := hv; simp at hb)]
      exact Nat.zero_le _
    | cons c l ih =>
      rw [total_cons]
      by_cases hc : P c
      · have := score_union_le (G := G) (p := p) (q := q)
          (U := fun v => A v ∧ ∃ b, b ∈ c :: l ∧ P b ∧ B b v)
          (A := fun v => A v ∧ B c v) (B := fun v => A v ∧ ∃ b, b ∈ l ∧ P b ∧ B b v) (by
            intro v
            constructor
            · rintro ⟨ha, b, hb, hp, hB⟩
              rcases List.mem_cons.mp hb with rfl | hb
              · exact .inl ⟨ha, hB⟩
              · exact .inr ⟨ha, b, hb, hp, hB⟩
            · rintro (⟨ha, hB⟩ | ⟨ha, b, hb, hp, hB⟩)
              · exact ⟨ha, c, by simp, hc, hB⟩
              · exact ⟨ha, b, by simp [hb], hp, hB⟩)
        rw [ind_pos hc]
        omega
      · rw [ind_neg hc, score_congr (V := fun v => A v ∧ ∃ b, b ∈ l ∧ P b ∧ B b v)]
        · omega
        · intro v
          constructor
          · rintro ⟨ha, b, hb, hp, hB⟩
            rcases List.mem_cons.mp hb with rfl | hb
            · exact absurd hp hc
            · exact ⟨ha, b, hb, hp, hB⟩
          · rintro ⟨ha, b, hb, hp, hB⟩
            exact ⟨ha, b, by simp [hb], hp, hB⟩
  refine Nat.le_trans (Nat.le_of_eq (score_congr ?_)) (this (List.finRange n))
  intro v
  constructor
  · intro ha
    obtain ⟨b, hp, hB⟩ := h v ha
    exact ⟨ha, b, List.mem_finRange b, hp, hB⟩
  · exact fun h => h.1

theorem total_list (S : VSet n) : ∃ L : List (Fin n), L.Nodup ∧ (∀ v, v ∈ L ↔ S v) ∧
    ∀ f : Fin n → Nat, total L f = sum (fun v => ind (S v) * f v) := by
  classical
  refine ⟨_, (List.nodup_finRange n).filter (fun v => decide (S v)), fun v => ?_, fun f => ?_⟩
  · simp
  · exact total_filter _ S f

theorem sum_mul_left (c : Nat) (f : Fin n → Nat) : sum (fun x => c * f x) = c * sum f := by
  have := total_mul (List.finRange n) f c
  unfold sum
  rw [Nat.mul_comm c, ← this]
  exact total_congr _ _ _ (fun x _ => Nat.mul_comm _ _)

namespace Tree

variable {T : Tree G (All n)} {a b c h i j u v w x y : Fin n}

/-- The subtree maxima F, with the special value q n at the root. -/
noncomputable def F (T : Tree G (All n)) (p q : Nat) (a : Fin n) : Nat :=
  open Classical in
  if a = T.root then q * n
  else score G p q (Classical.choose (max_score_exists G p q (T.Conf a)))

theorem F_root : T.F p q T.root = q * n := by simp [F]

theorem F_max (h : a ≠ T.root) :
    ∃ U : VSet n, (∀ v, U v → T.Conf a v) ∧ score G p q U = T.F p q a :=
  ⟨_, (Classical.choose_spec (max_score_exists G p q (T.Conf a))).1, by simp [F, h]⟩

theorem F_le (h : a ≠ T.root) {A : VSet n} (hA : ∀ v, A v → T.Conf a v) :
    score G p q A ≤ T.F p q a := by
  have := (Classical.choose_spec (max_score_exists G p q (T.Conf a))).2 A hA
  simpa [F, h] using this

/-- Equation (7) for a tree edge, with an arbitrary set on the far side. -/
theorem side (hs : Simple G) (ht : Tough G p q) (hh : T.node h) (hr : h ≠ T.root)
    {A B : VSet n} (hA : ∀ v, A v → T.Conf h v)
    (hB : ∀ v, B v → ∀ a, T.Q a v → ¬ T.Up a h) :
    score G p q A + score G p q B ≤ q * n := by
  have key : ∀ (A B : VSet n), (∀ v, A v → T.Conf h v) →
      (∀ v, B v → ∀ a, T.Q a v → ¬ T.Up a h) → ∀ x y, A x → B y →
      score G p q A + score G p q B ≤ q * n := by
    intro A B hA hB x y hx hy
    refine separated_score hs ht (fun u v hu hv => apart (T := T) hs (fun a ha ha' => ?_)) hx hy
    exact hB v hv a ha' ((up_top ha).trans (hA u hu))
  obtain ⟨x, hx, hx'⟩ := T.down_ne h hh hr
  obtain ⟨y, hy, hy'⟩ := T.up_ne h hh hr
  have cx : ∀ v, v = x → T.Conf h v := fun v e => e ▸ conf_of_priv hx hx'
  have cy : ∀ v, v = y → ∀ a, T.Q a v → ¬ T.Up a h := fun v e => e ▸ misses hh hr hy hy'
  by_cases h1 : ∃ x, A x <;> by_cases h2 : ∃ y, B y
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact key A B hA hB x y hx hy
  · obtain ⟨x, hx⟩ := h1
    have := key A _ hA cy x y hx rfl
    rw [score_empty (U := B) (fun v hv => h2 ⟨v, hv⟩)]
    omega
  · obtain ⟨y, hy⟩ := h2
    have := key _ B cx hB x y rfl hy
    rw [score_empty (U := A) (fun v hv => h1 ⟨v, hv⟩)]
    omega
  · rw [score_empty (U := B) (fun v hv => h2 ⟨v, hv⟩),
      score_empty (U := A) (fun v hv => h1 ⟨v, hv⟩)]
    omega

/-- Maximisers of siblings combine additively. -/
theorem collect (hs : Simple G) : ∀ L : List (Fin n), L.Nodup → (∀ b ∈ L, T.Child b a) →
    ∃ U : VSet n, (∀ v, U v → ∃ b, b ∈ L ∧ T.Conf b v) ∧
      total L (T.F p q) ≤ score G p q U := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨fun _ => False, fun _ h => h.elim, Nat.zero_le _⟩
  | cons c l ih =>
    intro nd hL
    have nd' := List.nodup_cons.mp nd
    obtain ⟨U, hU, hle⟩ := ih nd'.2 (fun b hb => hL b (by simp [hb]))
    have hc := hL c (by simp)
    obtain ⟨V, hV, hVe⟩ := F_max (T := T) (p := p) (q := q) hc.2.1
    refine ⟨fun v => V v ∨ U v, ?_, ?_⟩
    · rintro v (h | h)
      · exact ⟨c, by simp, hV v h⟩
      · obtain ⟨b, hb, hb'⟩ := hU v h
        exact ⟨b, by simp [hb], hb'⟩
    · rw [total_cons, ← hVe]
      have := score_separated (p := p) (q := q) hs (U := fun v => V v ∨ U v)
        (A := V) (B := U) (fun _ => Iff.rfl) (by
          intro u v hu hv
          obtain ⟨b, hb, hb'⟩ := hU v hv
          refine apart (T := T) hs (fun a ha ha' => ?_)
          have := hc.unique (hL b (by simp [hb])) ((up_top ha).trans (hV u hu))
            ((up_top ha').trans hb')
          exact nd'.1 (this ▸ hb))
      omega

/-- The children of a node never exceed it, so the weights below are honest differences. -/
theorem child_sum (hs : Simple G) (ht : Tough G p q) (a : Fin n) :
    sum (fun b => ind (T.Child b a) * T.F p q b) ≤ T.F p q a := by
  obtain ⟨L, nd, mem, tot⟩ := total_list (fun b => T.Child b a)
  rw [← tot]
  have hL : ∀ b ∈ L, T.Child b a := fun b hb => (mem b).mp hb
  by_cases hr : a = T.root
  · subst hr
    rw [F_root]
    cases L with
    | nil => exact Nat.zero_le _
    | cons c l =>
      have nd' := List.nodup_cons.mp nd
      have hc := hL c (by simp)
      obtain ⟨U, hU, hle⟩ := collect (p := p) (q := q) hs l nd'.2
        (fun b hb => hL b (by simp [hb]))
      obtain ⟨V, hV, hVe⟩ := F_max (T := T) (p := p) (q := q) hc.2.1
      have := side hs ht hc.1 hc.2.1 hV (B := U) (by
        intro v hv a ha e
        obtain ⟨b, hb, hb'⟩ := hU v hv
        have := hc.unique (hL b (by simp [hb])) e ((up_top ha).trans hb')
        exact nd'.1 (this ▸ hb))
      rw [total_cons]
      omega
  · obtain ⟨U, hU, hle⟩ := collect (p := p) (q := q) hs L nd hL
    refine Nat.le_trans hle (F_le hr (fun v hv => ?_))
    obtain ⟨b, hb, hb'⟩ := hU v hv
    exact Up.trans hb' (hL b hb).up

/-- Node weights. -/
noncomputable def m (T : Tree G (All n)) (p q : Nat) (a : Fin n) : Nat :=
  T.F p q a - sum (fun b => ind (T.Child b a) * T.F p q b)

theorem m_add (hs : Simple G) (ht : Tough G p q) (a : Fin n) :
    T.m p q a + sum (fun b => ind (T.Child b a) * T.F p q b) = T.F p q a := by
  have := child_sum (T := T) hs ht a
  unfold m
  omega

theorem m_le : T.m p q a ≤ T.F p q a := Nat.sub_le _ _

/-- The weight of a full subtree telescopes. -/
theorem mass_sub (hs : Simple G) (ht : Tough G p q) (ha : T.node a) :
    sum (fun u => ind (T.Up u a) * T.m p q u) = T.F p q a := by
  have e1 : sum (fun u => ind (T.Up u a) * T.m p q u) +
      sum (fun u => sum (fun b => ind (T.Up u a) * (ind (T.Child b u) * T.F p q b))) =
      sum (fun u => ind (T.Up u a) * T.F p q u) := by
    rw [← sum_add]
    apply sum_congr
    intro u
    rw [sum_mul_left, ← Nat.mul_add, m_add hs ht]
  have e2 : sum (fun u => sum (fun b => ind (T.Up u a) * (ind (T.Child b u) * T.F p q b))) =
      sum (fun b => ind (T.Up b a ∧ b ≠ a) * T.F p q b) := by
    rw [sum_swap]
    apply sum_congr
    intro b
    rw [sum_congr _ (fun u => ind (u = T.par b) *
      (ind (T.Up u a) * (ind (T.node b ∧ b ≠ T.root) * T.F p q b))), sum_single]
    · by_cases hb : T.node b ∧ b ≠ T.root
      · by_cases hu : T.Up (T.par b) a
        · have hc : T.Child b (T.par b) := ⟨hb.1, hb.2, rfl⟩
          rw [ind_pos hu, ind_pos hb, ind_pos (P := T.Up b a ∧ b ≠ a)
            ⟨hc.up.trans hu, fun e => hc.not_up (e ▸ hu)⟩]
          omega
        · rw [ind_neg hu, ind_neg (P := T.Up b a ∧ b ≠ a)]
          · omega
          · rintro ⟨h1, h2⟩
            rcases h1.first with h | h
            · exact h2 h
            · exact hu h.2
      · rw [ind_neg hb, ind_neg (P := T.Up b a ∧ b ≠ a)]
        · omega
        · rintro ⟨h1, h2⟩
          rcases h1.first with h | h
          · exact h2 h
          · exact hb ⟨h1.nodes.1, h.1⟩
    · intro u
      by_cases hu : u = T.par b
      · subst hu
        rw [ind_pos (P := T.par b = T.par b) rfl,
          ind_congr (P := T.Child b (T.par b)) (Q := T.node b ∧ b ≠ T.root)
            ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl⟩⟩]
        omega
      · rw [ind_neg hu, ind_neg (P := T.Child b u) (fun h => hu h.2.2.symm)]
        omega
  have e3 : sum (fun u => ind (T.Up u a) * T.F p q u) =
      sum (fun b => ind (T.Up b a ∧ b ≠ a) * T.F p q b) + T.F p q a := by
    rw [← sum_single (T.F p q) a, ← sum_add]
    apply sum_congr
    intro b
    by_cases hb : b = a
    · subst hb
      rw [ind_pos (Up.refl ha), ind_pos (P := b = b) rfl,
        ind_neg (P := T.Up b b ∧ b ≠ b) (fun h => h.2 rfl)]
      omega
    · rw [ind_neg hb, ind_congr (P := T.Up b a ∧ b ≠ a) (Q := T.Up b a)
        ⟨fun h => h.1, fun h => ⟨h, hb⟩⟩]
      omega
  omega

/-- Telescoping along the path from a leaf i to h, for a set R missing that path. -/
theorem path_mass (hs : Simple G) (ht : Tough G p q) (hi : T.Leaf i) {R : VSet n}
    (e : T.Up i h) : (∀ u, T.Up i u → T.Up u h → ∀ v, T.Q u v → ¬ R v) →
    score G p q (fun v => R v ∧ T.Conf h v) +
      sum (fun u => ind (T.Up i u ∧ T.Up u h) * T.m p q u) ≤ T.F p q h := by
  induction e with
  | refl hn =>
    intro miss
    rw [score_empty (U := fun v => R v ∧ T.Conf i v), sum_congr _ (fun u => ind (u = i) *
      T.m p q u), sum_single]
    · have := m_le (T := T) (p := p) (q := q) (a := i); omega
    · intro u
      rw [ind_congr (P := T.Up i u ∧ T.Up u i) (Q := u = i)
        ⟨fun h => hi.up h.2, fun h => by rw [h]; exact ⟨.refl hn, .refl hn⟩⟩]
    · rintro v ⟨hR, hc⟩
      have := hi.up hc
      exact miss i (.refl hn) (.refl hn) v (this ▸ T.top_bag v trivial) hR
  | step e hr ih =>
    rename_i d
    intro miss
    have hd : T.Child d (T.par d) := ⟨e.nodes.2, hr, rfl⟩
    have IH := ih (fun u h1 h2 => miss u h1 (h2.trans hd.up))
    generalize hh : T.par d = h at *
    generalize hS : sum (fun u => ind (T.Up i u ∧ T.Up u d) * T.m p q u) = S at IH
    have split : sum (fun u => ind (T.Up i u ∧ T.Up u h) * T.m p q u) = S + T.m p q h := by
      rw [← hS, ← sum_single (T.m p q) h, ← sum_add]
      apply sum_congr
      intro u
      by_cases huh : u = h
      · subst huh
        rw [ind_pos (P := u = u) rfl, ind_pos (P := T.Up i u ∧ T.Up u u)
          ⟨e.trans hd.up, .refl hd.up.nodes.2⟩,
          ind_neg (P := T.Up i u ∧ T.Up u d) (fun h => hd.not_up h.2)]
        omega
      · rw [ind_neg huh, ind_congr (P := T.Up i u ∧ T.Up u h) (Q := T.Up i u ∧ T.Up u d)]
        · omega
        · constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rcases h1.total e with h' | h'
            · exact h'
            · rcases h'.first with h' | ⟨_, h'⟩
              · rw [h']; exact .refl h1.nodes.2
              · rw [hh] at h'
                exact absurd (h'.antisymm h2) huh
          · exact fun h => ⟨h.1, h.2.trans hd.up⟩
    have cov := cover_score (G := G) (p := p) (q := q) (fun v => R v ∧ T.Conf h v)
      (fun b => T.Child b h) (fun b => T.Conf b) (by
        rintro v ⟨hR, hc⟩
        rcases Up.last hc with h' | ⟨b, hb, hb'⟩
        · exact absurd hR (miss h (e.trans hd.up) (.refl hd.up.nodes.2) v
            (h' ▸ T.top_bag v trivial))
        · exact ⟨b, hb, hb'⟩)
    have pt := sum_mono (fun b => ind (T.Child b h) * score G p q (fun v =>
        (R v ∧ T.Conf h v) ∧ T.Conf b v) + ind (b = d) * S)
      (fun b => ind (T.Child b h) * T.F p q b) (by
        intro b
        by_cases hbd : b = d
        · subst hbd
          rw [ind_pos (P := b = b) rfl, ind_pos hd, score_congr (V := fun v => R v ∧ T.Conf b v)
            (fun v => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hd.up⟩, h.2⟩⟩)]
          omega
        · rw [ind_neg hbd]
          by_cases hb : T.Child b h
          · have := F_le (p := p) (q := q) hb.2.1 (A := fun v => (R v ∧ T.Conf h v) ∧ T.Conf b v)
              (fun v h => h.2)
            rw [ind_pos hb]
            omega
          · rw [ind_neg hb]
            omega)
    rw [sum_add, sum_single (fun _ => S) d] at pt
    have := m_add (T := T) hs ht h
    rw [split]
    omega

/-- Equation (9). -/
theorem path_long (C : Ctx T p q) (hi : T.Leaf i) (hx : T.Sep i x) :
    sum (fun u => ind (T.Up i u ∧ T.Up u (T.top x)) * T.m p q u) < 2 * p + 2 * q := by
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_card (sep_two C hi) x
  obtain ⟨R, I, D⟩ := data_exists C hi hx hy hyx.symm
  have e := up_top hx.1
  have h1 := path_mass C.hs C.ht hi (R := R) e (fun u h1 h2 =>
    D.miss u (.inl (between hx.1 h1 h2)))
  have h2 := score_union_le (G := G) (p := p) (q := q) (U := R)
    (A := fun v => R v ∧ T.Conf (T.top x) v) (B := fun v => R v ∧ ¬ T.Conf (T.top x) v) (by
      intro v
      constructor
      · intro h
        by_cases h' : T.Conf (T.top x) v
        · exact .inl ⟨h, h'⟩
        · exact .inr ⟨h, h'⟩
      · exact fun h => h.elim (fun h => h.1) (fun h => h.1))
  have h3 : T.F p q (T.top x) + score G p q (fun v => R v ∧ ¬ T.Conf (T.top x) v) ≤ q * n := by
    by_cases hr : T.top x = T.root
    · rw [score_empty (U := fun v => R v ∧ ¬ T.Conf (T.top x) v), hr, F_root]
      · omega
      · rintro v ⟨_, h⟩
        apply h
        rw [hr]
        exact up_root (T.bag_node _ _ (T.top_bag v trivial))
    · obtain ⟨U, hU, hUe⟩ := F_max (T := T) (p := p) (q := q) hr
      rw [← hUe]
      apply side C.hs C.ht e.nodes.2 hr hU
      rintro v ⟨hR, hc⟩ a ha h
      exact D.miss _ (.inl (T.top_bag x trivial)) v (cross ha h hc) hR
  have h4 := D.big
  omega

/-- Equation (8), for the set of terminal ancestors of a leaf. -/
theorem path_term (C : Ctx T p q) (hi : T.Leaf i) :
    sum (fun u => ind (T.Up i u ∧ T.Term u) * T.m p q u) < 2 * p := by
  obtain ⟨c, hc, hm⟩ := exists_min (fun u => T.Up i u ∧ T.Term u) T.rank
    ⟨i, .refl hi.1, fun j k hj hk h1 h2 => (hi.up h1).trans (hi.up h2).symm⟩
  have hr : c ≠ T.root := by
    intro hr
    obtain ⟨x, _, _, _, _, h, _⟩ := reach_two C hi hc.2 hc.1
    apply h
    rw [hr]
    exact up_root (T.bag_node _ _ (T.top_bag x trivial))
  obtain ⟨U, hU, hUe⟩ := F_max (T := T) (p := p) (q := q) hr
  have h1 := term_small C hi hc.2 hc.1 hU
  have h2 := mass_sub (T := T) C.hs C.ht hc.1.nodes.2
  have h3 := sum_mono (fun u => ind (T.Up i u ∧ T.Term u) * T.m p q u)
    (fun u => ind (T.Up u c) * T.m p q u) (by
      intro u
      apply Nat.mul_le_mul_right
      apply ind_mono
      intro hu
      rcases hu.1.total hc.1 with h | h
      · exact h
      · by_cases e : c = u
        · rw [e]; exact .refl hu.1.nodes.2
        · have := h.rank_lt e
          have := hm u hu
          omega)
  omega

end Tree
end ChordalTough
